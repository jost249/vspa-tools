/-
Operand lexer of the assembler (the Lean twin of encoding/lex.py): splits an operand text into
registers, numbers, symbols (a label plus a constant offset), keywords and punctuation. Constant
expressions (numbers, `.set` symbols, operators, parentheses) fold into one number; a `+`/`-`
right after a register or `]` that starts such an expression becomes the number's sign.

Expression values follow the reference implementation (Python integers): `/` and `%` round to
−∞, comparisons and `!`/`&&`/`||` give 0/1 or an operand.
-/
import Std.Data.HashMap
import Std.Data.HashSet

namespace Vspa.Encode

inductive Lexeme where
  | reg (name : String)
  | num (v : Int)
  | sym (name : String) (off : Int)
  | id (name : String)
  | p (s : String)
  deriving Repr, BEq, Inhabited

/-- Register names (lower case → spelling) and keywords (lower case) of one instruction set. -/
structure LexConfig where
  regs : Std.HashMap String String
  keywords : Std.HashSet String

abbrev Syms := Std.HashMap String Int

def lowerS (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-! ## Tokens -/

private def isWordC (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$'
private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '.' || c == '$'
private def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
private def isSuffix (c : Char) : Bool := c == 'u' || c == 'U' || c == 'l' || c == 'L'

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else c.toNat - 'A'.toNat + 10

private def twoChar : List String := ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||"]

/-- Raw tokens: numbers, registers, identifiers, punctuation. -/
partial def rawTokens (cfg : LexConfig) (s : String) : Array Lexeme := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Lexeme := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 11 || c.toNat == 12 then
      i := i + 1; continue
    if c == '0' && i + 2 < cs.size && (cs[i+1]! == 'x' || cs[i+1]! == 'X') && isHex cs[i+2]! then
      let mut j := i + 2
      let mut v : Nat := 0
      while j < cs.size && isHex cs[j]! do
        v := v * 16 + hexVal cs[j]!; j := j + 1
      while j < cs.size && isSuffix cs[j]! do j := j + 1
      out := out.push (.num v); i := j; continue
    if c.isDigit then
      let mut j := i
      let mut v : Nat := 0
      while j < cs.size && cs[j]!.isDigit do
        v := v * 10 + (cs[j]!.toNat - '0'.toNat); j := j + 1
      while j < cs.size && isSuffix cs[j]! do j := j + 1
      out := out.push (.num v); i := j; continue
    if isIdStart c then
      let mut j := i
      while j < cs.size && isWordC cs[j]! do j := j + 1
      let w := String.ofList (cs.extract i j).toList
      match cfg.regs.get? (lowerS w) with
      | some r => out := out.push (.reg r)
      | none => out := out.push (.id w)
      i := j; continue
    if i + 1 < cs.size then
      let two := String.ofList [c, cs[i+1]!]
      if twoChar.contains two then
        out := out.push (.p two); i := i + 2; continue
    out := out.push (.p (String.singleton c)); i := i + 1
  return out

/-! ## Constant expressions (Python semantics) -/

inductive ETok where
  | val (v : Int)
  | op (s : String)
  deriving Repr, BEq, Inhabited

private def floorDiv (a b : Int) : Int := Int.fdiv a b
private def floorMod (a b : Int) : Int := Int.fmod a b
private def truth (v : Int) : Bool := v != 0
private def ofBool (b : Bool) : Int := if b then 1 else 0

-- Shifts past `maxShift` bits: no field holds such a value, so a left shift of a non-zero value
-- fails (instead of building a number of a billion bits) and a right shift gives the sign.
private def maxShift : Nat := 4096
private def shl (a b : Int) : Option Int :=
  if b < 0 then none
  else if b.toNat > maxShift then (if a = 0 then some 0 else none)
  else some (a * (2 ^ b.toNat : Nat))
private def shr (a b : Int) : Option Int :=
  if b < 0 then none
  else if b.toNat > maxShift then some (if a < 0 then -1 else 0)
  else some (Int.fdiv a ((2 ^ b.toNat : Nat) : Int))

/-- Bitwise operations on Python (two's complement, unbounded) integers. -/
private def bitop (f : Bool → Bool → Bool) (a b : Int) : Int :=
  -- represent with enough bits: both fit in n bits two's complement
  let n := (max a.natAbs b.natAbs).log2 + 2
  let m : Nat := 2 ^ n
  let ua := (a % (m : Int)).toNat
  let ub := (b % (m : Int)).toNat
  let r := Nat.bitwise f ua ub
  let sign := f (a < 0) (b < 0)
  if sign then (r : Int) - (m : Int) else (r : Int)

/-- Precedence climbing over the token list; `none` = the reference would raise. -/
partial def parseE (ts : Array ETok) : Option Int := do
  let (v, k) ← orE 0
  if k == ts.size then some v else none
where
  peek (i : Nat) : Option String := match ts[i]? with | some (.op s) => some s | _ => none
  orE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← andE i
    loopOr a j
  loopOr (a : Int) (j : Nat) : Option (Int × Nat) := do
    if peek j == some "||" then
      let (b, k) ← andE (j + 1)
      loopOr (if truth a then a else b) k
    else some (a, j)
  andE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← notE i
    loopAnd a j
  loopAnd (a : Int) (j : Nat) : Option (Int × Nat) := do
    if peek j == some "&&" then
      let (b, k) ← notE (j + 1)
      loopAnd (if truth a then b else a) k
    else some (a, j)
  notE (i : Nat) : Option (Int × Nat) := do
    if peek i == some "!" then
      let (a, j) ← notE (i + 1)
      some (ofBool (!truth a), j)
    else cmpE i
  cmpE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← borE i
    cmpChain a j true
  cmpChain (a : Int) (j : Nat) (acc : Bool) : Option (Int × Nat) := do
    match peek j with
    | some o =>
      if ["<", ">", "<=", ">=", "==", "!="].contains o then
        let (b, k) ← borE (j + 1)
        let r := match o with
          | "<" => a < b | ">" => a > b | "<=" => a ≤ b | ">=" => a ≥ b | "==" => a == b | _ => a != b
        -- Python: a < b < c is (a < b) and (b < c); a lone comparison gives a bool
        match peek k with
        | some o2 =>
          if ["<", ">", "<=", ">=", "==", "!="].contains o2 then
            if acc && r then cmpChain b k true else
            -- evaluate the rest for well-formedness, result False
            let (_, k2) ← cmpChain b k false
            some (0, k2)
          else some (ofBool (acc && r), k)
        | none => some (ofBool (acc && r), k)
      else some (a, j)
    | none => some (a, j)
  borE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← xorE i
    loopBor a j
  loopBor (a : Int) (j : Nat) : Option (Int × Nat) := do
    if peek j == some "|" then
      let (b, k) ← xorE (j + 1); loopBor (bitop (· || ·) a b) k
    else some (a, j)
  xorE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← bandE i
    loopXor a j
  loopXor (a : Int) (j : Nat) : Option (Int × Nat) := do
    if peek j == some "^" then
      let (b, k) ← bandE (j + 1); loopXor (bitop (· != ·) a b) k
    else some (a, j)
  bandE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← shE i
    loopBand a j
  loopBand (a : Int) (j : Nat) : Option (Int × Nat) := do
    if peek j == some "&" then
      let (b, k) ← shE (j + 1); loopBand (bitop (· && ·) a b) k
    else some (a, j)
  shE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← addE i
    loopSh a j
  loopSh (a : Int) (j : Nat) : Option (Int × Nat) := do
    match peek j with
    | some "<<" => let (b, k) ← addE (j + 1); let r ← shl a b; loopSh r k
    | some ">>" => let (b, k) ← addE (j + 1); let r ← shr a b; loopSh r k
    | _ => some (a, j)
  addE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← mulE i
    loopAdd a j
  loopAdd (a : Int) (j : Nat) : Option (Int × Nat) := do
    match peek j with
    | some "+" => let (b, k) ← mulE (j + 1); loopAdd (a + b) k
    | some "-" => let (b, k) ← mulE (j + 1); loopAdd (a - b) k
    | _ => some (a, j)
  mulE (i : Nat) : Option (Int × Nat) := do
    let (a, j) ← unE i
    loopMul a j
  loopMul (a : Int) (j : Nat) : Option (Int × Nat) := do
    match peek j with
    | some "*" => let (b, k) ← unE (j + 1); loopMul (a * b) k
    | some "/" => let (b, k) ← unE (j + 1); if b == 0 then none else loopMul (floorDiv a b) k
    | some "%" => let (b, k) ← unE (j + 1); if b == 0 then none else loopMul (floorMod a b) k
    | _ => some (a, j)
  unE (i : Nat) : Option (Int × Nat) := do
    match peek i with
    | some "-" => let (a, j) ← unE (i + 1); some (-a, j)
    | some "+" => let (a, j) ← unE (i + 1); some (a, j)
    | some "~" => let (a, j) ← unE (i + 1); some (-a - 1, j)
    | _ => atom i
  atom (i : Nat) : Option (Int × Nat) := do
    match ts[i]? with
    | some (.val v) => some (v, i + 1)
    | some (.op "(") =>
      let (a, j) ← orE (i + 1)
      if peek j == some ")" then some (a, j + 1) else none
    | _ => none

private def exprOps : List String :=
  ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "~", "(", ")", "<", ">", "<=", ">=", "==", "!=",
   "&&", "||", "!"]

/-- The lexemes of an operand text. -/
partial def lex (cfg : LexConfig) (syms : Syms) (args : String) : Array Lexeme := Id.run do
  let raw := rawTokens cfg args
  let isSym (t : Lexeme) : Bool := match t with
    | .id n => !(syms.contains n) && !(cfg.keywords.contains (lowerS n))
    | _ => false
  let isAtom (t : Lexeme) : Bool := match t with
    | .num _ => true
    | .id n => syms.contains n || isSym t
    | _ => false
  let mut out : Array Lexeme := #[]
  let mut i := 0
  while i < raw.size do
    let t := raw[i]!
    let prev := out.back?
    let opstart := prev.isNone || prev == some (.p ",") || prev == some (.p "[")
    let signpos := match prev with
      | some (.reg _) => true
      | some (.p "]") => true
      | _ => false
    let nextOk := i + 1 < raw.size && (isAtom raw[i+1]! || raw[i+1]! == .p "(")
    let begins := isAtom t || (t == .p "(" && opstart) ||
      ((t == .p "+" || t == .p "-" || t == .p "~") && (opstart || signpos) && nextOk)
    if !begins then
      out := out.push t; i := i + 1; continue
    let mut j := i
    let mut depth : Nat := 0
    let mut e0 : Array ETok := #[]
    let mut e1 : Array ETok := #[]
    let mut sym : Option String := none
    let mut stop := false
    while j < raw.size && !stop do
      let u := raw[j]!
      if isSym u then
        if sym.isSome then stop := true
        else
          match u with
          | .id n => sym := some n
          | _ => pure ()
          e0 := e0.push (.val 0); e1 := e1.push (.val 1)
          j := j + 1
      else if isAtom u then
        let v : Int := match u with
          | .num v => v
          | .id n => syms.getD n 0
          | _ => 0
        e0 := e0.push (.val v); e1 := e1.push (.val v)
        j := j + 1
      else
        match u with
        | .p o =>
          if exprOps.contains o then
            if o == "(" then
              depth := depth + 1
              e0 := e0.push (.op o); e1 := e1.push (.op o); j := j + 1
            else if o == ")" then
              if depth == 0 then stop := true
              else
                depth := depth - 1
                e0 := e0.push (.op o); e1 := e1.push (.op o); j := j + 1
            else
              e0 := e0.push (.op o); e1 := e1.push (.op o); j := j + 1
          else stop := true
        | _ => stop := true
    match parseE e0, (if sym.isSome then parseE e1 else (parseE e0).map (· + 1)) with
    | some v0, some v1 =>
      match sym with
      | none => out := out.push (.num v0); i := j
      | some n =>
        if v1 - v0 == 1 then
          out := out.push (.sym n v0); i := j
        else
          out := out.push t; i := i + 1
    | _, _ => out := out.push t; i := i + 1
  return out

/-- Operand skeleton: `%` register, `#` number or symbol, `@` keyword, punctuation as is. -/
def skeleton (lx : Array Lexeme) : String :=
  lx.foldl (fun s t => s ++ match t with
    | .reg _ => "%" | .num _ => "#" | .sym _ _ => "#" | .id _ => "@" | .p q => q) ""

/-- Register-class signature (`ag.p.num` …), with the given register classes. -/
def sigOf (cls : String → String) (lx : Array Lexeme) : String :=
  ".".intercalate (lx.toList.map fun t => match t with
    | .reg r => cls r | .num _ => "num" | .sym _ _ => "num" | .id _ => "id" | .p _ => "p")

/-- Mnemonic and operand text of a micro-op. -/
def splitOp (op : String) : String × String :=
  let cs := op.toList.dropWhile Char.isWhitespace
  let mn := cs.takeWhile (fun c => !c.isWhitespace)
  let rest := (cs.drop mn.length).dropWhile Char.isWhitespace
  (String.ofList mn, String.ofList (rest.reverse.dropWhile Char.isWhitespace).reverse)

end Vspa.Encode
