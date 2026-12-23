/-
Minimal C preprocessor for hand-written `.sx`: comments, line continuations,
`#define`/`#undef` (object- and function-like, textual substitution),
`#if/#ifdef/#ifndef/#elif/#else/#endif` (C semantics: an undefined identifier in
`#if` is 0). `#include` is NOT followed (reported as info); `##`/`#` operators are
not implemented. Never throws: anything odd becomes a `Diag`.
-/
import VspaModel.Basic
import VspaModel.Sx.Text
import VspaModel.Sx.Expr
import Std.Data.HashMap

namespace Vspa.Sx

structure Macro where
  params : Option (List String)
  body   : Chars
  deriving Inhabited

abbrev Defines := Std.HashMap String Macro

/-- Predefined macros of `fsvspacc -arch vspa2 -au_count <n>`. -/
def predefined (auCount : Nat) : Defines :=
  (({} : Defines).insert "__AU_COUNT__" ⟨none, (toString auCount).toList⟩).insert
    "__VSPA2__" ⟨none, "1".toList⟩

/-- Remove `//` and `/* */` comments, keeping newlines (so line numbers survive). -/
def stripComments (s : Chars) : Chars := Id.run do
  let mut out : Array Char := #[]
  let mut st : Nat := 0   -- 0 normal, 1 line comment, 2 block comment, 3 string
  let mut prev : Char := ' '
  let mut skipNext := false
  let arr := s.toArray
  for h : i in [0:arr.size] do
    let c := arr[i]
    let nxt := arr[i+1]?.getD ' '
    if skipNext then
      skipNext := false
      prev := c
      continue
    match st with
    | 0 =>
      if c == '/' && nxt == '/' then st := 1; skipNext := true
      else if c == '/' && nxt == '*' then st := 2; skipNext := true; out := out.push ' '
      else
        if c == '"' then st := 3
        out := out.push c
    | 1 =>
      if c == '\n' then st := 0; out := out.push c
    | 2 =>
      if c == '*' && nxt == '/' then st := 0; skipNext := true
      else if c == '\n' then out := out.push c
    | _ =>
      out := out.push c
      if c == '"' && prev != '\\' then st := 0
      if c == '\n' then st := 0
    prev := c
  return out.toList

/-- Split a macro-call argument list `( a, (b,c), d )` starting at `(`.
Returns the arguments and the rest after `)`. -/
partial def splitArgs (s : Chars) : Option (List Chars × Chars) :=
  match s with
  | '(' :: r => go r 0 [] []
  | _ => none
where
  go : Chars → Nat → List Char → List Chars → Option (List Chars × Chars)
  | [], _, _, _ => none
  | c :: r, d, cur, acc =>
    if c == '(' then go r (d+1) (c :: cur) acc
    else if c == ')' then
      if d == 0 then some ((acc.reverse ++ [cur.reverse]).map trimC, r)
      else go r (d-1) (c :: cur) acc
    else if c == ',' && d == 0 then go r d [] (cur.reverse :: acc)
    else go r d (c :: cur) acc

/-- Replace parameter identifiers in a macro body. -/
def substParams (body : Chars) (ps : List String) (args : List Chars) : Chars := Id.run do
  let mut out : Array Char := #[]
  let mut s := body
  let mut fuel := body.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    match s with
    | [] => break
    | c :: r =>
      if isIdStart c then
        let id := s.takeWhile isIdChar
        let name := String.ofList id
        match ps.findIdx? (· == name) with
        | some k => out := out ++ (args[k]?.getD []).toArray
        | none => out := out ++ id.toArray
        s := s.drop id.length
      else
        out := out.push c
        s := r
  return out.toList

/-- Macro-expand a line. `hide` blocks recursive self-expansion. -/
partial def expand (defs : Defines) (hide : List String) (depth : Nat) (s : Chars) : Chars :=
  if depth > 40 then s else go s #[]
where
  go : Chars → Array Char → Chars
  | [], out => out.toList
  | c :: r, out =>
    if c.isDigit then
      -- numbers like 0x1F or 12UL are not identifiers
      let lit := (c :: r).takeWhile (fun d => d.isAlphanum || d == '_' || d == '.')
      go ((c :: r).drop lit.length) (out ++ lit.toArray)
    else if isIdStart c then
      let id := (c :: r).takeWhile isIdChar
      let rest := (c :: r).drop id.length
      let name := String.ofList id
      if hide.contains name then go rest (out ++ id.toArray) else
      match defs.get? name with
      | some ⟨none, body⟩ =>
        go rest (out ++ (expand defs (name :: hide) (depth+1) body).toArray)
      | some ⟨some ps, body⟩ =>
        match splitArgs (trimL rest) with
        | some (args, rest') =>
          let args := args.map (expand defs hide (depth+1))
          let b := substParams body ps args
          go rest' (out ++ (expand defs (name :: hide) (depth+1) b).toArray)
        | none => go rest (out ++ id.toArray)
      | none => go rest (out ++ id.toArray)
    else go r (out.push c)

/-- Evaluate a `#if` expression: `defined X` / `defined(X)` first, then macro
expansion, then remaining identifiers count as 0. -/
def evalIf (defs : Defines) (e : Chars) : Option Int := do
  -- resolve `defined`
  let rec resolve (s : Chars) (fuel : Nat) : Chars :=
    match fuel, s with
    | 0, _ => s
    | _, [] => []
    | f+1, c :: r =>
      if isIdStart c then
        let id := (c :: r).takeWhile isIdChar
        let rest := (c :: r).drop id.length
        if String.ofList id == "defined" then
          let r1 := trimL rest
          let (paren, r2) := match r1 with
            | '(' :: x => (true, trimL x)
            | x => (false, x)
          match takeIdent r2 with
          | some (n, r3) =>
            let r4 := if paren then (match trimL r3 with | ')' :: x => x | x => x) else r3
            (if defs.contains n then " 1 " else " 0 ").toList ++ resolve r4 f
          | none => id ++ resolve rest f
        else id ++ resolve rest f
      else c :: resolve r f
  let e1 := resolve e (e.length + 1)
  let e2 := expand defs [] 0 e1
  let ts ← tokenize e2
  evalToks (fun _ => some 0) ts

structure PPLine where
  line : Nat
  text : Chars

structure PPResult where
  lines : Array PPLine
  diags : Array Diag

private structure Cond where
  parentActive : Bool
  taken : Bool
  active : Bool

/-- Run the preprocessor over a whole file. -/
def preprocess (file : String) (src : String) (defs0 : Defines) : PPResult := Id.run do
  let text := stripComments src.toList
  -- split into numbered lines
  let raw : Array Chars := ((splitTop' text).toArray)
  let mut lines : Array PPLine := #[]
  let mut diags : Array Diag := #[]
  let mut defs := defs0
  let mut conds : List Cond := []
  let mut i := 0
  let mut includesNoted := false
  while i < raw.size do
    let lineNo := i + 1
    -- join backslash continuations
    let mut cur := raw[i]!
    while (trimC cur).getLast? == some '\\' && i + 1 < raw.size do
      cur := (trimC cur).dropLast ++ [' '] ++ raw[i+1]!
      i := i + 1
    i := i + 1
    let t := trimL cur
    let active := conds.head?.map (·.active) |>.getD true
    match t with
    | '#' :: r =>
      let r := trimL r
      let (dname, rest) := (takeIdent r).getD ("", r)
      let rest := trimL rest
      match dname with
      | "define" =>
        if active then
          match takeIdent rest with
          | some (name, r2) =>
            match r2 with
            | '(' :: _ =>
              match splitArgs r2 with
              | some (ps, body) =>
                defs := defs.insert name ⟨some (ps.map String.ofList), trimC body⟩
              | none =>
                diags := diags.push ⟨file, lineNo, "SX-cpp-define", .warning,
                  s!"cannot parse the parameter list of macro {name}"⟩
            | _ => defs := defs.insert name ⟨none, trimC r2⟩
          | none =>
            diags := diags.push ⟨file, lineNo, "SX-cpp-define", .warning, "#define without a name"⟩
      | "undef" =>
        if active then
          if let some (name, _) := takeIdent rest then defs := defs.erase name
      | "ifdef" | "ifndef" =>
        let isDef := match takeIdent rest with
          | some (n, _) => defs.contains n
          | none => false
        let v := if dname == "ifdef" then isDef else !isDef
        conds := ⟨active, active && v, active && v⟩ :: conds
      | "if" =>
        let v := match evalIf defs rest with
          | some x => x != 0
          | none => false
        if active && (evalIf defs rest).isNone then
          diags := diags.push ⟨file, lineNo, "SX-cpp-if", .warning,
            s!"cannot evaluate #if {String.ofList (trimC rest)}; taken as false"⟩
        conds := ⟨active, active && v, active && v⟩ :: conds
      | "elif" =>
        match conds with
        | c :: cs =>
          if c.taken then conds := { c with active := false } :: cs
          else
            let v := c.parentActive && ((evalIf defs rest).map (· != 0)).getD false
            conds := { c with active := v, taken := v } :: cs
        | [] => diags := diags.push ⟨file, lineNo, "SX-cpp-if", .warning, "#elif without #if"⟩
      | "else" =>
        match conds with
        | c :: cs => conds := { c with active := c.parentActive && !c.taken, taken := true } :: cs
        | [] => diags := diags.push ⟨file, lineNo, "SX-cpp-if", .warning, "#else without #if"⟩
      | "endif" =>
        match conds with
        | _ :: cs => conds := cs
        | [] => diags := diags.push ⟨file, lineNo, "SX-cpp-if", .warning, "#endif without #if"⟩
      | "include" =>
        if active && !includesNoted then
          includesNoted := true
          diags := diags.push ⟨file, lineNo, "SX-cpp-include", .info,
            "#include is not followed; macros from headers are unknown (pass them with -D)"⟩
      | "error" =>
        if active then
          diags := diags.push ⟨file, lineNo, "SX-cpp-error", .warning,
            s!"#error in the active configuration: {String.ofList (trimC rest)}"⟩
      | _ => pure ()   -- #pragma, #line, `# comment` lines of NXP sources
    | _ =>
      if active then
        lines := lines.push ⟨lineNo, expand defs [] 0 cur⟩
  if !conds.isEmpty then
    diags := diags.push ⟨file, raw.size, "SX-cpp-if", .warning, "unterminated #if"⟩
  return ⟨lines, diags⟩
where
  splitTop' (s : Chars) : List Chars := Id.run do
    let mut out : Array Chars := #[]
    let mut cur : Array Char := #[]
    for c in s do
      if c == '\n' then out := out.push cur.toList; cur := #[]
      else cur := cur.push c
    out := out.push cur.toList
    return out.toList

end Vspa.Sx
