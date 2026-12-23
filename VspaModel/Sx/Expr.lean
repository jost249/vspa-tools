/-
Integer constant expressions, as used by `#if` and by assembler operands such as
`set.VRAptr rS0, 5*(16*4)+2`. C precedence, `Int` arithmetic, no floats.
Unknown identifiers are resolved by a caller-supplied environment.
-/
import VspaModel.Sx.Text

namespace Vspa.Sx

inductive Tok where
  | num (n : Int)
  | ident (s : String)
  | op (s : String)
  | lp | rp
  deriving Repr, BEq, Inhabited

private def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a C integer literal (decimal, `0x` hex, `0b` binary, leading-0 octal,
`u`/`l` suffixes ignored). `none` for floats and junk. -/
def parseIntLit (s : Chars) : Option Int :=
  let s := s.filter (fun c => c != '_')
  let s := (s.reverse.dropWhile (fun c => c == 'u' || c == 'U' || c == 'l' || c == 'L')).reverse
  let digits (base : Nat) (ds : Chars) : Option Nat :=
    if ds.isEmpty then none else
    ds.foldl (fun acc c => do
      let a ← acc
      let v ← hexVal c
      if v < base then pure (a * base + v) else none) (some 0)
  match s with
  | '0' :: 'x' :: r | '0' :: 'X' :: r => (digits 16 r).map Int.ofNat
  | '0' :: 'b' :: r | '0' :: 'B' :: r => (digits 2 r).map Int.ofNat
  | '0' :: r@(_ :: _) => (digits 8 r).map Int.ofNat
  | _ => (digits 10 s).map Int.ofNat

private def twoCharOps : List String :=
  ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||"]

/-- Tokenize; `none` on characters that cannot occur in an integer expression. -/
partial def tokenize (s : Chars) : Option (List Tok) :=
  go s []
where
  go : Chars → List Tok → Option (List Tok)
  | [], acc => some acc.reverse
  | c :: r, acc =>
    if isSpace c then go r acc
    else if c == '(' then go r (.lp :: acc)
    else if c == ')' then go r (.rp :: acc)
    else if c.isDigit then
      let lit := (c :: r).takeWhile (fun d => d.isAlphanum || d == '_')
      if (c :: r).drop lit.length |>.head? |>.any (· == '.') then none else
      match parseIntLit lit with
      | some n => go ((c :: r).drop lit.length) (.num n :: acc)
      | none => none
    else if isIdStart c then
      let id := (c :: r).takeWhile isIdChar
      go ((c :: r).drop id.length) (.ident (String.ofList id) :: acc)
    else
      match r with
      | d :: r' =>
        let two := String.ofList [c, d]
        if twoCharOps.contains two then go r' (.op two :: acc)
        else if "+-*/%<>&|^!~?:".toList.contains c then go r (.op (String.singleton c) :: acc)
        else none
      | [] =>
        if "+-*/%<>&|^!~".toList.contains c then go r (.op (String.singleton c) :: acc)
        else none

private def binPrec : String → Option Nat
  | "||" => some 1 | "&&" => some 2 | "|" => some 3 | "^" => some 4 | "&" => some 5
  | "==" => some 6 | "!=" => some 6
  | "<" => some 7 | "<=" => some 7 | ">" => some 7 | ">=" => some 7
  | "<<" => some 8 | ">>" => some 8
  | "+" => some 9 | "-" => some 9
  | "*" => some 10 | "/" => some 10 | "%" => some 10
  | _ => none

private def b2i (b : Bool) : Int := if b then 1 else 0

private def pow2 (k : Nat) : Int := Int.ofNat (2 ^ k)

private def applyBin (o : String) (a b : Int) : Option Int :=
  match o with
  | "||" => some (b2i (a != 0 || b != 0))
  | "&&" => some (b2i (a != 0 && b != 0))
  | "|" => some ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b).toInt)
  | "^" => some ((BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b).toInt)
  | "&" => some ((BitVec.ofInt 64 a &&& BitVec.ofInt 64 b).toInt)
  | "==" => some (b2i (a == b)) | "!=" => some (b2i (a != b))
  | "<" => some (b2i (a < b)) | "<=" => some (b2i (a ≤ b))
  | ">" => some (b2i (a > b)) | ">=" => some (b2i (a ≥ b))
  | "<<" => if b < 0 || b > 63 then none else some (a * pow2 b.toNat)
  | ">>" => if b < 0 || b > 63 then none else some (a / pow2 b.toNat)
  | "+" => some (a + b) | "-" => some (a - b) | "*" => some (a * b)
  | "/" => if b == 0 then none else some (a.tdiv b)
  | "%" => if b == 0 then none else some (a.tmod b)
  | _ => none

mutual
  /-- `env` resolves identifiers (`none` = unknown, which makes the whole value unknown). -/
  partial def parseUnary (env : String → Option Int) : List Tok → Option (Int × List Tok)
    | .num n :: r => some (n, r)
    | .ident s :: r => (env s).map (·, r)
    | .lp :: r => do
        let (v, r) ← parseBin env 1 r
        match r with
        | .rp :: r' => some (v, r')
        | _ => none
    | .op "-" :: r => do let (v, r) ← parseUnary env r; pure (-v, r)
    | .op "+" :: r => parseUnary env r
    | .op "!" :: r => do let (v, r) ← parseUnary env r; pure (b2i (v == 0), r)
    | .op "~" :: r => do let (v, r) ← parseUnary env r; pure (-v - 1, r)
    | _ => none

  partial def parseBin (env : String → Option Int) (minPrec : Nat) (ts : List Tok) :
      Option (Int × List Tok) := do
    let (lhs, rest) ← parseUnary env ts
    climb env minPrec lhs rest

  partial def climb (env : String → Option Int) (minPrec : Nat) (lhs : Int) :
      List Tok → Option (Int × List Tok)
    | .op o :: r =>
      match binPrec o with
      | some p =>
        if p < minPrec then some (lhs, .op o :: r) else do
          let (rhs, r') ← parseBin env (p + 1) r
          let v ← applyBin o lhs rhs
          climb env minPrec v r'
      | none =>
        if o == "?" && minPrec ≤ 1 then do
          -- ternary, right-associative, lowest precedence
          let (a, r1) ← parseBin env 1 r
          match r1 with
          | .op ":" :: r2 => do
              let (b, r3) ← parseBin env 1 r2
              pure (if lhs != 0 then a else b, r3)
          | _ => none
        else some (lhs, .op o :: r)
    | ts => some (lhs, ts)
end

/-- Evaluate a whole token list; trailing tokens make it `none`. -/
def evalToks (env : String → Option Int) (ts : List Tok) : Option Int := do
  let (v, rest) ← parseBin env 1 ts
  if rest.isEmpty then pure v else none

/-- Evaluate an expression string with all identifiers unknown. -/
def evalConst (s : String) : Option Int := do
  let ts ← tokenize s.toList
  evalToks (fun _ => none) ts

end Vspa.Sx
