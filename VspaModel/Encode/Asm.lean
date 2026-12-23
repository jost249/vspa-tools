/-
`vspa-as` core: preprocessed `.sx` text → section bytes, the same bytes as NXP `vspa2-as`.
The Lean twin of encoding/asm.py (which was used to discover the rules against vspa2-as).

Front end (gas-like): macros (parameters, `:vararg`, `:req`, defaults), `.if/.elseif/.else/.endif`,
`.ifb/.ifnb/.ifdef/.ifndef`, `.rept/.endr`, `.set/.equ`, labels, sections, data directives.
Back end: each micro-op → candidate encodings from the target description (`Target.asmForms`) →
one family per op and a bundle format → HW pairing of scalar-only bundles → 64-bit words.
IPPU code (`.ippu` … `.vcpu`) → one 32-bit word per bundle.

Packing rules of vspa2-as (all observed, docs/ENCODING.md §4): two consecutive single-S bundles
share one HW word unless the second has a label, either has a Z/X op (rts, loop markers, fnop…),
either sits in a branch's two delay slots or inside a hardware loop, or a directive statement or a
cpp line marker lies between them.
-/
import VspaModel.Target.Data
import VspaModel.Encode.Record
import VspaModel.Encode.Lex

namespace Vspa.Encode

open Vspa.Target

/-! ## Target lookup tables -/

def vcpuCfg : LexConfig :=
  { regs := Std.HashMap.ofList (vcpuRegs.map fun (r, _, _) => (lowerS r, r)),
    keywords := Std.HashSet.ofList vcpuKeywords }

def ippuCfg : LexConfig :=
  { regs := Std.HashMap.ofList (ippuRegs.map fun (r, _) => (lowerS r, r)),
    keywords := Std.HashSet.ofList ippuKeywords }

def vcpuClass : Std.HashMap String String := Std.HashMap.ofList (vcpuRegs.map fun (r, c, _) => (r, c))
def vcpuSub : Std.HashMap String String := Std.HashMap.ofList (vcpuRegs.map fun (r, _, s) => (r, s))
def ippuClass : Std.HashMap String String := Std.HashMap.ofList ippuRegs

/-- Spellings by (mnemonic, skeleton, signature), separately for the VCPU and the IPPU. -/
def formIndex (ippu : Bool) : Std.HashMap (String × String × String) (Array Nat) := Id.run do
  let mut m : Std.HashMap (String × String × String) (Array Nat) := {}
  for k in [0:asmForms.size] do
    let f := asmForms[k]!
    let isI := match records[f.record]? with | some r => r.family == .I | none => false
    if isI == ippu then
      let key := (f.mnemonic, f.skeleton, f.sig)
      m := m.insert key ((m.getD key #[]).push k)
  return m

/-- One candidate encoding of a micro-op. -/
structure Cand where
  family : Family
  code : Nat
  form : Nat
  deriving Inhabited

def isPow2 (v : Int) : Bool := v > 0 && (v.toNat &&& (v.toNat - 1)) == 0

/-- Field values for spelling `f` from the operand lexemes, if the spelling accepts them. -/
def matchForm (f : AsmForm) (sub : String → String) (lx : Array Lexeme) : Option Nat := do
  let r ← records[f.record]?
  let holes := lx.filter (fun t => match t with | .p _ => false | _ => true)
  let mut vals : Array Nat := Array.replicate r.fields.length 0
  let mut seen : Array (Nat × String) := #[]       -- regset members per field
  -- registers of a group (`g4:g5`, `g4:g5:g6:g7`) share one field: each member must give the same
  -- value there, which holds only for consecutive registers (vspa2-as rejects the others)
  let mut regVal : Array (Option Nat) := Array.replicate r.fields.length none
  let mut h := 0
  for o in f.operands do
    let t ← holes[h]?
    match o with
    | .ignore => pure ()
    | .table k ent =>
      let name ← match t with
        | .reg n => some n
        | .id n => some (lowerS n)
        | _ => none
      let u ← ent.lookup name
      if let some k := k then
        if let .reg _ := t then
          if let some v := regVal[k]?.join then
            if v != u then none
          regVal := regVal.set! k (some u)
        vals := vals.modify k (· ||| u)
    | .regset k ent =>
      let name ← match t with | .reg n => some n | _ => none
      let u ← ent.lookup name
      let key := k.getD 0
      if seen.contains (key, name) then none
      seen := seen.push (key, name)
      if let some k := k then vals := vals.modify k (· ||| u)
    | .num k lg step off lo hi xc =>
      let hv : Int ← match t with
        | .num v => some v
        | .sym _ _ => some 0
        | _ => none
      let x : Int ← if lg then (if isPow2 hv then some (hv.toNat.log2 : Int) else none) else some hv
      if hv < lo || hv > hi || x % ((2 ^ step : Nat) : Int) != 0 then none
      if let some k := k then
        let w := match r.fields[k]? with | some fd => fd.pos.length | none => 0
        let m : Int := ((2 ^ w : Nat) : Int)
        let u := ((Int.fdiv x ((2 ^ step : Nat) : Int) - off) % m).toNat ^^^ xc
        vals := vals.modify k (· ||| u)
    h := h + 1
  if let some (hs, allowed) := f.combos then
    let tup := hs.map fun i => match holes[i]? with
      | some (.reg n) => sub n
      | _ => ""
    if !allowed.contains tup then none
  return r.code vals.toList

def subFor (ippu : Bool) (n : String) : String :=
  if ippu then ippuClass.getD n n else vcpuSub.getD n n

def vcpuIndex : Std.HashMap (String × String × String) (Array Nat) := formIndex false

/-- Words with a meaning of their own that vspa2-as also takes as a label where that meaning does not
fit (`set.loop g9, S1, E1`, `jmp max`; each word asked in `jmp W`, 2026-12-23). The others are reserved:
the g, a, R and r registers, `sp`, `H`, the modes `S0…`, `S1…`, `S2…`, the precisions and the nco registers. -/
def labelRegs : List String := ["s0", "s1", "s2"]
def labelWord (w : String) : Bool :=
  ["s1realconj", "s1cplxconj", "s1r2cconj", "s1r2cim0", "s1r2cre0"].contains w ||
    !(["h", "half", "half_fixed", "single"].contains w || w.startsWith "nco_" ||
      ["s0", "s1", "s2"].any (fun m => w.startsWith m))

/-- `vcpuCfg` with these words as symbols. -/
def labelCfg : LexConfig :=
  { regs := labelRegs.foldl (·.erase ·) vcpuCfg.regs,
    keywords := Std.HashSet.ofList (vcpuKeywords.filter (!labelWord ·)) }

/-- The operand lexemes of a micro-op. An operand word is a register or keyword if some spelling of the
op takes it there, otherwise, if it may be one, a label. -/
def lexOp (ippu : Bool) (syms : Syms) (op : String) : Array Lexeme :=
  let (mn, args) := splitOp op
  if ippu then lex ippuCfg syms args else
  let lx := lex vcpuCfg syms args
  let may := lx.any fun t => match t with
    | .reg n => labelRegs.contains (lowerS n) | .id n => labelWord (lowerS n) | _ => false
  let has (lx : Array Lexeme) : Bool :=
    (vcpuIndex.getD (lowerS mn, skeleton lx, sigOf (fun r => vcpuClass.getD r r) lx) #[]).any
      fun k => (matchForm asmForms[k]! (subFor false) lx).isSome
  if !may || has lx then lx else
  let lx' := lex labelCfg syms args
  if has lx' then lx' else lx

def candidates (idx : Std.HashMap (String × String × String) (Array Nat)) (ippu : Bool)
    (syms : Syms) (op : String) : Array Cand := Id.run do
  let mn := (splitOp op).1
  let lx := lexOp ippu syms op
  let cls := fun r => if ippu then ippuClass.getD r r else vcpuClass.getD r r
  let key := (lowerS mn, skeleton lx, sigOf cls lx)
  let mut out := #[]
  for k in idx.getD key #[] do
    let f := asmForms[k]!
    match matchForm f (subFor ippu) lx, records[f.record]? with
    | some c, some r => out := out.push ⟨r.family, c, k⟩
    | _, _ => pure ()
  return out

/-- Holes (non-punctuation operands) of op that are relocated symbols. -/
def symHoles (syms : Syms) (op : String) : List Nat :=
  let lx := lexOp false syms op
  let holes := lx.toList.filter (fun t => match t with | .p _ => false | _ => true)
  (holes.zipIdx.filter (fun (t, _) => match t with | .sym _ _ => true | _ => false)).map (·.2)

/-! ## Items -/

structure BundleI where
  ops : List String
  labels : List String
  line : Nat
  syms : Syms
  deriving Inhabited

inductive Item where
  | bundle (b : BundleI)
  /-- Data bytes; `rel`: relocated fields (byte offset in `bytes`, symbol, addend, ELF type);
  `space`: from `.space`, which alone does not make vspa2-as write a section. -/
  | data (bytes : List UInt8) (labels : List String) (line : Nat)
      (rel : List (Nat × String × Int × Nat) := []) (space : Bool := false)
  | barrier (line : Nat)
  /-- Alignment to `n` bytes. -/
  | align (n : Nat) (labels : List String) (line : Nat) (sym : String)
  | ippu (b : BundleI)
  /-- A label definition: its address is the location counter here. -/
  | label (name : String)
  /-- `.size name, expr`: `expr` is evaluated with `.` = the location counter here. -/
  | size (name expr : String) (line : Nat)
  deriving Inhabited

structure Param where
  name : String
  kind : Option String
  dflt : Option String

/-- The ELF attributes of a section (ENCODING.md §7a): type (1 PROGBITS, 7 NOTE, 8 NOBITS, 14-16
the array types), flags (1 write, 2 allocate, 4 execute, 0x10 merge, 0x20 strings, 0x400 TLS,
0x20000000 IPPU code) and entry size. -/
structure SecAttr where
  type : Nat := 1
  flags : Nat := 0
  entsize : Nat := 0
  deriving BEq, Inhabited

structure St where
  macros : Std.HashMap String (List Param × List String) := {}
  syms : Syms := {}
  secs : Array (String × Array Item) := #[(".text", #[])]
  /-- The attributes of each section, fixed when it is first named. -/
  attrs : Std.HashMap String SecAttr := Std.HashMap.ofList [(".text", { flags := 6 })]
  /-- What vspa2-as warns about and assembles nevertheless. -/
  warnings : Array (Nat × String) := #[]
  cur : Nat := 0
  pending : List String := []
  unsupported : Array (Nat × String) := #[]
  ippu : Bool := false
  /-- Symbols in order of creation (first mention), the order vspa2-as numbers them in. -/
  order : Array String := #[]
  seen : Std.HashSet String := {}
  globals : Std.HashSet String := {}
  /-- ELF symbol type from `.type` (1 object, 2 function). -/
  types : Std.HashMap String Nat := {}
  /-- `.icomm`/`.comm` symbols: section index (SHN_*), alignment, size. -/
  commons : Std.HashMap String (Nat × Nat × Nat) := {}
  /-- Names defined by `.set`/`.equ` (absolute symbols). -/
  absolute : Std.HashSet String := {}
  aligns : Nat := 0

abbrev M := StateT St (Except String)

def stripComment (ln : String) : String := Id.run do
  let cs := ln.toList.toArray
  let mut out : Array Char := #[]
  for i in [0:cs.size] do
    if cs[i]! == '#' || (cs[i]! == '/' && i + 1 < cs.size && cs[i+1]! == '/') then break
    out := out.push cs[i]!
  return String.ofList out.toList

def trimS (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

def rtrimS (s : String) : String := String.ofList (s.toList.reverse.dropWhile Char.isWhitespace).reverse

/-- Python `str.split(None, n)`-style: first word and the (left-trimmed) rest. -/
def firstWord (s : String) : String × String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  let w := cs.takeWhile (fun c => !c.isWhitespace)
  (String.ofList w, String.ofList ((cs.drop w.length).dropWhile Char.isWhitespace))

def isSymStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '.' || c == '$'
def isSymC (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$'

/-- `^\s*([A-Za-z_.$][\w.$]*)\s*:(?!:)` -/
def matchLabel (s : String) : Option (String × String) :=
  let cs := s.toList.dropWhile Char.isWhitespace
  match cs with
  | c :: _ =>
    if !isSymStart c then none else
    let nm := cs.takeWhile isSymC
    let r := (cs.drop nm.length).dropWhile Char.isWhitespace
    match r with
    | ':' :: ':' :: _ => none
    | ':' :: rest => some (String.ofList nm, String.ofList rest)
    | _ => none
  | [] => none

def evalExpr (syms : Syms) (e : String) : Except String Int :=
  match (lex vcpuCfg syms e).toList with
  | [.num v] => .ok v
  | _ => .error s!"cannot evaluate {e.quote}"

/-- Split at commas outside parentheses (reference `split_top`). -/
def splitTop (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  let mut depth : Int := 0
  for ch in s.toList do
    if ch == '(' then depth := depth + 1
    else if ch == ')' then depth := depth - 1
    if ch == ',' && depth == 0 then
      out := out.push (String.ofList cur.reverse); cur := []
    else cur := ch :: cur
  let last := String.ofList cur.reverse
  if (trimS last) != "" then out := out.push last
  return out.toList

/-! ## Back end: statements -/

def pushItem (it : Item) : M Unit :=
  modify fun st => { st with secs := st.secs.modify st.cur (fun (n, xs) => (n, xs.push it)) }

/-- A section's own symbol in `St.order`: no source name contains a space. -/
def sectionSym (name : String) : String := "section " ++ name

def flagX : Nat := 4
def flagIppu : Nat := 0x20000000

/-- The attributes vspa2-as gives a section by its name (measured, ENCODING.md §7a). -/
def namedAttr (name : String) : Option SecAttr :=
  let family (p : String) := name == p || name.startsWith (p ++ ".")
  if family ".text" || name == ".init" || name == ".fini" then some { flags := 6 }
  else if family ".bss" || family ".sbss" then some { type := 8, flags := 3 }
  else if family ".data" || name == ".data1" || family ".sdata" || name == ".got" then
    some { flags := 3 }
  else if family ".rodata" || name == ".rodata1" || family ".sdata2" || family ".sbss2" then
    some { flags := 2 }
  else if family ".tdata" then some { flags := 0x403 }
  else if family ".tbss" then some { type := 8, flags := 0x403 }
  else if name == ".plt" then some { type := 8, flags := 6 }
  else if family ".gnu.linkonce.b" then some { type := 8, flags := 3 }
  else if name == ".init_array" then some { type := 14, flags := 3 }
  else if name == ".fini_array" then some { type := 15, flags := 3 }
  else if name == ".preinit_array" then some { type := 16, flags := 3 }
  else if name == ".note.GNU-stack" then some {}
  else if name.startsWith ".note" then some { type := 7 }
  else none

/-- What a `.section` line states after the name: flags, type, entry size (none: not stated). -/
structure SecDecl where
  flags : Option Nat := none
  type : Option Nat := none
  entsize : Nat := 0

/-- The arguments of `.section` after the name. What is not modelled is an error, not a guess. -/
def parseSecDecl (args : List String) : Except String SecDecl := do
  let fl :: rest := args | return {}
  let fl := trimS fl
  unless fl.length ≥ 2 && fl.startsWith "\"" && fl.endsWith "\"" do
    throw s!".section: the flags must be a string, found {fl}"
  let mut flags := 0
  for c in ((fl.drop 1).dropEnd 1).toString.toList do
    match c with
    | 'a' => flags := flags ||| 2
    | 'w' => flags := flags ||| 1
    | 'x' => flags := flags ||| 4
    | 'M' => flags := flags ||| 0x10
    | 'S' => flags := flags ||| 0x20
    | c => throw s!".section: flag {c} is not supported (a, w, x, M, S are)"
  let ty :: rest := rest | return { flags := some (flags - (flags &&& 0x10)) }
  let ty := trimS ty
  let some ty := [("progbits", 1), ("note", 7), ("nobits", 8)].lookup (ty.drop 1).toString
    | throw s!".section: type {ty} is not supported (@progbits, @nobits, @note are)"
  match rest with
  | [] => return { flags := some (flags - (flags &&& 0x10)), type := some ty }
  | [n] =>
    let some n := (trimS n).toNat? | throw s!".section: bad entry size {n}"
    if flags &&& 0x10 == 0 || n == 0 then throw ".section: an entry size without the flag M"
    return { flags := some flags, type := some ty, entsize := n }
  | _ => throw ".section: too many arguments"

def warn (line : Nat) (s : String) : M Unit :=
  modify fun st => { st with warnings := st.warnings.push (line, s) }

/-- What vspa2-as warns about in a data constant of `size` bytes that it cuts to the field: `v` has 64 bits
there, and the bits above the field must be a zero or sign extension of it (measured, 2026-12-23). -/
def truncated (size : Nat) (v : Int) : Option String :=
  let hex (n : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 n)
  let u := (v % ((2 ^ 64 : Nat) : Int)).toNat
  let m := 2 ^ (8 * size)
  if v.natAbs ≥ 2 ^ 64 then some s!"bignum truncated to {size} bytes"
  else if u < m || u ≥ 2 ^ 64 - m / 2 then none
  else some s!"value {hex u} truncated to {hex (u % m)}"

/-- Go to a section. Its attributes are fixed the first time: by its name, by what is stated, or
the union of both; what a known name does not allow is taken as stated, with a warning. Different
attributes later are ignored, with a warning. In IPPU mode an executable section is IPPU code. -/
def setSection (name : String) (line : Nat := 0) (d : SecDecl := {}) (sym : Bool := true) :
    M Unit := do
  let st ← get
  -- `.data` and `.bss` exist from the start, as `.text` does
  let known := st.attrs.get? name <|>
    (if name == ".data" || name == ".bss" then namedAttr name else none)
  let attr ← match known with
    | some a =>
      if d.type.any (· != a.type) then
        warn line s!"ignoring changed section type for {name}"
      -- flags without a type mean a section with contents, unless the name itself says NOBITS
      let contents := a.type == 8 && d.type.isNone && (namedAttr name).all (·.type != 8)
      if d.flags.any (fun f => f != 0 && (contents || f != a.flags &&& 0xffff)) then
        warn line s!"ignoring changed section attributes for {name}"
      pure a
    | none =>
      let n := namedAttr name
      let nf := (n.map (·.flags)).getD 0
      let nt := (n.map (·.type)).getD 1
      let f := d.flags.getD 0
      let array := 14 ≤ nt && nt ≤ 16
      if n.isSome && d.type.any (· != nt) && nt != 7 then
        warn line s!"{if array then "ignoring" else "setting"} incorrect section type for {name}"
      let extra := n.isSome && f ||| nf ||| 0x30 != nf ||| 0x30
      if extra && !name.startsWith ".note" then warn line s!"setting incorrect section attributes for {name}"
      pure { type := if array then nt else d.type.getD nt, flags := if extra then f else f ||| nf,
             entsize := d.entsize }
  let attr := if st.ippu && attr.flags &&& flagX != 0
    then { attr with flags := attr.flags ||| flagIppu } else attr
  modify fun st =>
    let st := { st with attrs := st.attrs.insert name attr }
    match st.secs.findIdx? (·.1 == name) with
    | some k => { st with cur := k }
    | none => { st with secs := st.secs.push (name, #[]), cur := st.secs.size,
                        order := if sym then st.order.push (sectionSym name) else st.order }

/-- `.ippu`: IPPU code follows, in `.itext`; `.vcpu`: VCPU code, in `.text`. -/
def setUnit (ippu : Bool) : M Unit := do
  modify fun st => { st with ippu }
  -- a section that `.ippu` creates gets its symbol after all others (`Elf.object`)
  setSection (if ippu then ".itext" else ".text") (sym := false)
  if ippu then
    modify fun st =>
      let a := st.attrs.getD ".itext" {}
      { st with attrs := st.attrs.insert ".itext" { a with flags := a.flags ||| flagIppu ||| 6 } }

def takeLabels (labels : List String) : M (List String) := do
  let st ← get
  set { st with pending := [] }
  return st.pending ++ labels

def addPending (labels : List String) : M Unit :=
  modify fun st => { st with pending := st.pending ++ labels }

/-- Create symbol `n` if it does not exist yet (symbol order = order of first mention). -/
def mention (n : String) : M Unit :=
  modify fun st => if st.seen.contains n then st else
    { st with seen := st.seen.insert n, order := st.order.push n }

/-- The relocated symbols a micro-op mentions, left to right. -/
def symsIn (ippu : Bool) (syms : Syms) (op : String) : List String :=
  (lexOp ippu syms op).toList.filterMap fun t => match t with | .sym n _ => some n | _ => none

/-- The identifiers of an expression, left to right. -/
def identsIn (e : String) : List String := Id.run do
  let mut out := []
  let mut cur : List Char := []
  let mut inId := false
  for c in e.toList ++ [' '] do
    if inId && isSymC c then cur := c :: cur
    else
      if inId then out := out ++ [String.ofList cur.reverse]
      inId := false; cur := []
      if isSymStart c then inId := true; cur := [c]
  return out

/-- Labels: create, and mark the location in the current section. -/
def defineLabels (labels : List String) : M Unit :=
  for l in labels do mention l; pushItem (.label l)

/-! ### Expression relocations (ENCODING.md §8)

A data field whose expression is more than `sym ± c` becomes a stack program of relocations at the
field's offset: 0xfd push (a symbol, or symbol 0 with a constant), 0xfe operator, 0xff store with
the field's type. The shapes below are the ones measured against vspa2-as (GAS-shaped: an operator
node carries its own additive constant); everything else is an error, never a silent guess. -/

/-- A relocatable value as vspa2-as builds it: a constant, `sym + c`, `-sym + c`, or an operator
node (ENCODING.md §8 code) with its own additive constant `c`, all in source units. -/
inductive RV where
  | const (k : Int)
  | sym (s : String) (c : Int)
  | neg (s : String) (c : Int)
  | node (op : Nat) (l : RV) (r : Option RV) (c : Int)
  deriving Inhabited

def RV.addC (v : RV) (k : Int) : RV :=
  match v with
  | .const x => .const (x + k)
  | .sym s c => .sym s (c + k)
  | .neg s c => .neg s (c + k)
  | .node o l r c => .node o l r (c + k)

/-- vspa2-as operator codes (0xfe entries). -/
def relOpCode (o : String) : Option Nat :=
  match o with
  | "*" => some 4 | "/" => some 5 | "%" => some 6 | "+" => some 7 | "-" => some 8
  | "<<" => some 0xb | ">>" => some 0xc | "&" => some 0x13 | "|" => some 0x14 | "^" => some 0x15
  | _ => none

/-- Two constants under a binary operator (non-negative operands where C and GAS could differ). -/
def foldConst (o : String) (a b : Int) : Except String Int := do
  let nn := a ≥ 0 && b ≥ 0
  match o with
  | "+" => pure (a + b) | "-" => pure (a - b) | "*" => pure (a * b)
  | "/" => if nn && b != 0 then pure (a / b) else throw s!"constant {a} / {b}"
  | "%" => if nn && b != 0 then pure (a % b) else throw s!"constant {a} % {b}"
  | "<<" => if nn && b ≤ 64 then pure (a * (2 ^ b.toNat : Nat)) else throw s!"constant {a} << {b}"
  | ">>" => if nn && b ≤ 64 then pure (a / (2 ^ b.toNat : Nat)) else throw s!"constant {a} >> {b}"
  | "&" => if nn then pure ((a.toNat &&& b.toNat : Nat) : Int) else throw s!"constant {a} & {b}"
  | "|" => if nn then pure ((a.toNat ||| b.toNat : Nat) : Int) else throw s!"constant {a} | {b}"
  | "^" => if nn then pure ((a.toNat ^^^ b.toNat : Nat) : Int) else throw s!"constant {a} ^ {b}"
  | _ => throw s!"operator {o}"

/-- `a o b` the way vspa2-as combines them (measured shapes; see `check_directives.py`). -/
def relBin (o : String) (a b : RV) : Except String RV := do
  let some code := relOpCode o | throw s!"operator {o} in a relocated expression"
  match a, b with
  | .const x, .const y => return .const (← foldConst o x y)
  | _, .const y =>
    if o == "+" then return a.addC y
    if o == "-" then return a.addC (-y)
    return .node code a (some b) 0
  | .const x, _ =>
    if o == "+" then return b.addC x
    if o == "*" then return .node code a (some b) 0
    throw s!"`{x} {o} <relocated>` (vspa2-as rejects a relocated right operand of -; others unmeasured)"
  | .sym s1 c1, .sym s2 c2 =>
    if o == "+" then return .node code (.sym s1 0) (some (.sym s2 0)) (c1 + c2)
    if o == "-" then return .node code (.sym s1 0) (some (.sym s2 0)) (c1 - c2)
    return .node code a (some b) 0
  | _, _ =>
    if o == "-" then
      match a, b with
      | .node .., .sym _ 0 => return .node code a (some b) 0
      | _, _ => throw "a relocated difference other than `<expr> - sym` (vspa2-as rejects it)"
    return .node code a (some b) 0

inductive RTok where
  | atom (s : String)
  | op (s : String)
  deriving BEq, Inhabited

def relTokens (e : String) : Except String (Array RTok) := do
  let cs := e.toList.toArray
  let mut out : Array RTok := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c.isWhitespace then i := i + 1
    else if isSymC c then
      let mut j := i
      while j < cs.size && isSymC cs[j]! do j := j + 1
      out := out.push (.atom (String.ofList (cs.extract i j).toList)); i := j
    else if (c == '<' || c == '>') && i + 1 < cs.size && cs[i + 1]! == c then
      out := out.push (.op (String.ofList [c, c])); i := i + 2
    else if "+-*/%&|^~()".contains c then
      out := out.push (.op c.toString); i := i + 1
    else throw s!"character {c.toString.quote} in a relocated expression"
  return out

/-- Parse a relocated expression. Operators of one parenthesis level must be `+ - * / %` (C and
GAS agree on their precedence) or all one other operator (`<<`, `>>`, `&`, `|`, `^`): GAS ranks
`<<` with `*` and `& | ^` above `+`, C does not, so a mix needs parentheses. -/
partial def parseRel (syms : Syms) (ts : Array RTok) : Except String RV := do
  let (v, k) ← level 0
  if k != ts.size then throw "unbalanced parentheses or a trailing token"
  return v
where
  unary (i : Nat) : Except String (RV × Nat) := do
    match ts[i]? with
    | some (.op "-") =>
      let (v, j) ← unary (i + 1)
      match v with
      | .const k => return (.const (-k), j)
      | .sym s 0 => return (.neg s 0, j)
      | _ => throw "unary - of a relocated expression other than a symbol (vspa2-as rejects it)"
    | some (.op "+") => unary (i + 1)
    | some (.op "~") =>
      let (v, j) ← unary (i + 1)
      match v with
      | .const k => return (.const (-k - 1), j)
      | _ => return (.node 2 v none 0, j)
    | some (.op "(") =>
      let (v, j) ← level (i + 1)
      if ts[j]? == some (.op ")") then return (v, j + 1) else throw "missing )"
    | some (.atom a) =>
      match evalExpr syms a with
      | .ok k => return (.const k, i + 1)
      | .error _ =>
        if a.toList.head?.any isSymStart then return (.sym a 0, i + 1)
        else throw s!"bad operand {a.quote}"
    | _ => throw "operand expected"
  level (i : Nat) : Except String (RV × Nat) := do
    -- operands and operators of this level, left to right
    let (v0, j0) ← unary i
    let mut vs := #[v0]
    let mut os : Array String := #[]
    let mut j := j0
    while true do
      match ts[j]? with
      | some (.op o) =>
        if (relOpCode o).isNone then break
        let (v, j') ← unary (j + 1)
        vs := vs.push v; os := os.push o; j := j'
      | _ => break
    let arith := os.all (["+", "-", "*", "/", "%"].contains ·)
    if !arith && !(os.all (· == os[0]!)) then
      throw "operators of different precedence in GAS and C at one level: add parentheses"
    -- `* / %` first (left to right), then the rest left to right
    let mut terms : Array RV := #[vs[0]!]
    let mut tops : Array String := #[]
    for k in [0:os.size] do
      let o := os[k]!
      if arith && ["*", "/", "%"].contains o then
        terms := terms.set! (terms.size - 1) (← relBin o terms.back! vs[k + 1]!)
      else
        terms := terms.push vs[k + 1]!; tops := tops.push o
    let mut acc := terms[0]!
    for k in [0:tops.size] do
      acc ← relBin tops[k]! acc terms[k + 1]!
    return (acc, j)

/-- The stack program of `v` as an operand: (symbol or "", addend, 0xfd/0xfe). `scale` is the
factor of additive constants (2 in `.word`, 1 in `.short`/`.byte`; measured). -/
partial def relProg (scale : Int) : RV → Except String (List (String × Int × Nat))
  | .const k => pure [("", k, 0xfd)]
  | .sym s c => pure ([(s, 0, 0xfd)] ++ if c == 0 then [] else [("", c * scale, 0xfd), ("", 7, 0xfe)])
  | .neg s c =>
    if c != 0 then throw "-sym + c inside a relocated expression (unmeasured)"
    else pure [(s, 0, 0xfd), ("", 1, 0xfe)]
  | .node o l r c => do
    if c != 0 && o == 8 then
      -- vspa2-as puts the constant into the addend of the minuend's push. For `sym1 - sym2 + c`
      -- that is right (the linker adds push addends); for `<expr> - sym + c` it lands on the
      -- subtrahend and the linked value has -c (measured): refuse that one
      match l, r with
      | .sym s 0, some (.sym t 0) =>
        return [(s, c * scale, 0xfd), (t, 0, 0xfd), ("", 8, 0xfe)]
      | _, _ => throw "a constant added to `<expr> - sym` (vspa2-as links it with the wrong sign)"
    let el ← relProg scale l
    let er ← match r with | some x => relProg scale x | none => pure []
    pure (el ++ er ++ [("", (o : Int), 0xfe)] ++
      if c == 0 then [] else [("", c * scale, 0xfd), ("", 7, 0xfe)])

/-- vspa2-as takes the constant beside a symbol, in assembler units, only if it fits the field: `size`
bytes, signed or unsigned (measured at the limits, 2026-12-23). A larger one would wrap in the 32-bit
addend and give another address. -/
def fitsReloc (size : Nat) (c : Int) : Bool :=
  let m : Int := ((2 ^ (8 * size) : Nat) : Int);
  decide (-m ≤ c ∧ c < m)

/-- The relocations of a data field of `size` bytes holding the non-constant expression `e`:
(symbol or "", addend, ELF type), all at the field's offset. A 32-bit field of a section that is
not loaded (`alloc` false) has type 3 and an unscaled addend, a loaded one type 12. -/
def dataRelocs (syms : Syms) (size : Nat) (alloc : Bool) (e : String) : Except String (List (String × Int × Nat)) := do
  if size == 8 then throw ".quad of a symbol is not supported"
  let ty := if size == 4 then (if alloc then 12 else 3) else size
  let scale : Int := if size == 4 && alloc then 2 else 1
  let v ← parseRel syms (← relTokens e)
  let c := match v with
    | .sym _ c | .neg _ c | .node 8 (.sym _ 0) (some (.sym _ 0)) c => c
    | _ => 0
  if !fitsReloc size c then throw s!"the offset {c} does not fit {size} bytes"
  match v with
  | .const _ => throw "constant expression in a relocated field"
  | .sym s c => pure [(s, c * scale, ty)]
  | .neg s c => pure [("", c * scale, 0xfd), (s, 0, 0xfd), ("", 8, 0xfe), ("", (ty : Int), 0xff)]
  | v => do pure ((← relProg scale v) ++ [("", (ty : Int), 0xff)])

/-- `sym`, `sym + c`, `sym - c` (c a constant expression): the symbol and c. -/
def symPlus (syms : Syms) (e : String) : Option (String × Int) := do
  let e := trimS e
  let cs := e.toList
  let c0 ← cs.head?
  guard (isSymStart c0)
  let nm := String.ofList (cs.takeWhile isSymC)
  let rest := trimS (String.ofList (cs.drop nm.length))
  if rest.isEmpty then return (nm, 0)
  let sgn : Int ← if rest.startsWith "+" then pure 1 else if rest.startsWith "-" then pure (-1) else none
  match evalExpr syms (rest.drop 1).toString with
  | .ok c => return (nm, sgn * c)
  | .error _ => none

/-- A string literal with the escapes `\n \t \0 \\ \"`, as bytes (ASCII). -/
def strLit (e : String) : Option (List UInt8) := do
  guard (e.length ≥ 2 && e.startsWith "\"" && e.endsWith "\"")
  let mut out : List UInt8 := []
  let mut esc := false
  for c in ((e.drop 1).dropRight 1).toString.toList do
    if esc then
      out := out ++ [(match c with | 'n' => 10 | 't' => 9 | '0' => 0 | c => c.toNat).toUInt8]
      esc := false
    else if c == '\\' then esc := true
    else out := out ++ [c.toNat.toUInt8]
  return out

/-- A section name as written, with or without quotes. -/
def secName (s : String) : String :=
  let s := trimS s
  if s.length ≥ 2 && s.startsWith "\"" && s.endsWith "\"" then ((s.drop 1).dropEnd 1).toString else s

def statement (line : Nat) (labels : List String) (s : String) : M Unit := do
  let st ← get
  let low := lowerS s
  if low.startsWith "." then
    -- the directive name ends at any white space (`.globl<TAB>_f`, as fsvspacc writes it)
    let cs := s.toList
    let dl := cs.takeWhile (fun c => !c.isWhitespace)
    let d := String.ofList ((lowerS (String.ofList dl)).toList.reverse.dropWhile (· == ',')).reverse
    let arg := trimS (String.ofList (cs.drop dl.length))
    if d == ".section" then
      let args := splitTop arg
      match parseSecDecl (args.drop 1) with
      | .ok d => setSection (secName (args.headD "")) line d
      | .error e => throw s!"line {line}: {e}"
      addPending labels
    else if d == ".text" || d == ".data" || d == ".bss" then
      setSection d line; addPending labels
    else if d == ".ippu" then setUnit true
    else if d == ".vcpu" then setUnit false
    else if [".word", ".long", ".int", ".4byte", ".quad", ".short", ".hword", ".2byte", ".byte"].contains d then
      let size := if d == ".quad" then 8 else if [".short", ".hword", ".2byte"].contains d then 2
        else if d == ".byte" then 1 else 4
      let alloc := (st.attrs.getD (st.secs[st.cur]!).1 {}).flags &&& 2 != 0
      let mut out : List UInt8 := []
      let mut rel : List (Nat × String × Int × Nat) := []
      for e in splitTop arg do
        match evalExpr st.syms e with
        | .ok v =>
          if let some m := truncated size v then warn line m
          let u := (v % ((2 ^ (8 * size) : Nat) : Int)).toNat
          out := out ++ (List.range size).map (fun k => ((u >>> (8 * k)) % 256).toUInt8)
        | .error err =>
          -- a relocated field, zero in the section: `sym ± c` is one relocation typed by width
          -- (.word 12 with addend 2·c, .short 2 / .byte 1 with addend c); anything more a stack
          -- program (ENCODING.md §8)
          let rs ← match dataRelocs st.syms size alloc e with
            | .ok rs => pure rs
            | .error m => throw s!"line {line}: {err}; as a relocation: {m}"
          for (nm, _, _) in rs do if nm != "" then mention nm
          rel := rel ++ rs.map fun (nm, a, ty) => (out.length, nm, a, ty)
          out := out ++ List.replicate size 0
      let ls ← takeLabels labels
      pushItem (.data out ls line rel)
    else if [".space", ".zero", ".skip"].contains d then
      let ps := splitTop arg
      let n ← StateT.lift (evalExpr st.syms (ps.headD "0"))
      let fill ← match ps with
        | [_, f] => StateT.lift (evalExpr st.syms f)
        | _ => pure 0
      -- a fill value that is cut makes the bytes data for vspa2-as; else `.space` alone writes no section
      let cut := truncated 1 fill
      if n > 0 then if let some m := cut then warn line m
      let ls ← takeLabels labels
      pushItem (.data (List.replicate n.toNat ((fill % 256).toNat.toUInt8)) ls line [] cut.isNone)
    else if [".ascii", ".asciz", ".string"].contains d then
      let mut out : List UInt8 := []
      for e in splitTop arg do
        let some bs := strLit (trimS e) | throw s!"line {line}: bad string {e}"
        out := out ++ bs ++ (if d == ".ascii" then [] else [0])
      let ls ← takeLabels labels
      pushItem (.data out ls line)
    else if [".align", ".balign", ".p2align"].contains d then
      let n ← StateT.lift (evalExpr st.syms ((arg.splitOn ",").headD ""))
      -- `.align` counts 16-bit words, the other two bytes
      let n := if d == ".p2align" then 2 ^ n.toNat else if d == ".align" then 2 * n.toNat else n.toNat
      let ls ← takeLabels labels
      let k := st.aligns
      let sym := s!"__align_{k}"
      mention sym
      modify fun st => { st with aligns := k + 1 }
      pushItem (.align n ls line sym)
    else if d == ".global" || d == ".globl" then
      for nm in splitTop arg do
        mention (trimS nm)
        modify fun st => { st with globals := st.globals.insert (trimS nm) }
      addPending labels
    else if d == ".type" then
      match splitTop arg with
      | [nm, ty] =>
        mention (trimS nm)
        let t := lowerS (trimS ty)
        let ty := if t == "@function" || t == "%function" then 2
          else if t == "@object" || t == "%object" then 1 else 0
        modify fun st => { st with types := st.types.insert (trimS nm) ty }
      | _ => throw s!"line {line}: bad .type"
      addPending labels
    else if d == ".size" then
      match splitTop arg with
      | [nm, e] =>
        mention (trimS nm)
        for x in identsIn e do if x != "." then mention x
        pushItem (.size (trimS nm) e line)
      | _ => throw s!"line {line}: bad .size"
      addPending labels
    else if d == ".icomm" || d == ".comm" then
      match splitTop arg with
      | nm :: e :: _ =>
        let n := (← StateT.lift (evalExpr st.syms e)).toNat
        let al := Id.run do
          let mut a := 1
          while a < n && a < 16 do a := 2 * a
          return a
        mention (trimS nm)
        let shn : Nat := if d == ".icomm" then 0xff01 else 0xfff2
        modify fun st => { st with commons := st.commons.insert (trimS nm) (shn, al, n) }
      | _ => throw s!"line {line}: bad {d}"
      addPending labels
    else if [".file", ".ident", ".local", ".weak", ".lcomm", ".extern"].contains d then
      addPending labels
    else
      modify fun st => { st with unsupported := st.unsupported.push (line, s) }
    return
  let ops := (s.splitOn ";").map trimS |>.filter (· != "")
  if ops.isEmpty then return
  for op in ops do
    for x in symsIn st.ippu st.syms op do mention x
  let ls ← takeLabels labels
  let b : BundleI := { ops, labels := ls, line, syms := st.syms }
  pushItem (if st.ippu then .ippu b else .bundle b)

def barrier (line : Nat) : M Unit := pushItem (.barrier line)

/-! ## Front end -/

partial def skipBlock (lines : Array (Nat × String)) (i : Nat) (opn cls : String) : Except String Nat := do
  let mut depth := 1
  let mut i := i
  while i < lines.size do
    let w := (firstWord (lowerS (trimS (stripComment lines[i]!.2)))).1
    i := i + 1
    if w == opn then depth := depth + 1
    else if w == cls then
      depth := depth - 1
      if depth == 0 then return i
  throw s!"unterminated {opn}"

def parseParam (p : String) : Param :=
  let cs := p.toList
  let nm := cs.takeWhile (fun c => c.isAlphanum || c == '_')
  let r := cs.drop nm.length
  let (kind, r) := match r with
    | ':' :: rest =>
      let k := rest.takeWhile (fun c => c.isAlpha)
      (some (String.ofList k), rest.drop k.length)
    | _ => (none, r)
  let dflt := match r with
    | '=' :: rest => some (String.ofList rest)
    | _ => none
  { name := String.ofList nm, kind, dflt }

/-- Split at commas and whitespace, dropping empty parts (`re.split(r"[,\s]+", …)`). -/
def splitParams (s : String) : List String :=
  (s.split (fun c => c == ',' || c.isWhitespace)).toList.map (·.toString) |>.filter (· != "")

def replaceAll (s pat rep : String) : String := s.replace pat rep

def expand (params : List Param) (body : List String) (arg : String) : List String := Id.run do
  let hasVar := params.any (·.kind == some "vararg")
  let arg := if hasVar then arg else trimS (String.ofList (arg.toList.reverse.dropWhile (· == ';')).reverse)
  let mut vals : Array (String × String) := #[]
  let mut rest := arg
  for p in params do
    if p.kind == some "vararg" then
      vals := vals.push (p.name, trimS rest); rest := ""
      break
    let (v, r) := match rest.splitOn "," with
      | v :: r => if r.isEmpty then (v, "") else (v, ",".intercalate r)
      | [] => ("", "")
    rest := r
    let v := trimS v
    vals := vals.push (p.name, if v != "" then v else p.dflt.getD "")
  -- longest names first (stable)
  let sorted := vals.toList.mergeSort (fun a b => a.1.length ≥ b.1.length)
  return body.map fun t =>
    let t := sorted.foldl (fun t (n, v) => replaceAll t ("\\" ++ n) v) t
    replaceAll t "\\()" ""

def isDigitLine (raw : String) : Bool :=
  -- re.match(r"\s*#\s*\d+", raw)
  match raw.toList.dropWhile Char.isWhitespace with
  | '#' :: r => match r.dropWhile Char.isWhitespace with
    | c :: _ => c.isDigit
    | [] => false
  | _ => false

partial def run (lines : Array (Nat × String)) : M Unit := do
  let mut i := 0
  let mut cond : Array (Bool × Bool) := #[]
  while i < lines.size do
    let (no, raw) := lines[i]!
    i := i + 1
    let active := cond.all (·.1)
    if (raw.toList.dropWhile Char.isWhitespace).head? == some '#' then
      if isDigitLine raw && active then barrier no
      continue
    let ln := rtrimS (stripComment raw)
    let s := trimS ln
    let low := lowerS s
    let word := (firstWord low).1
    let rest1 := (firstWord s).2
    if word.startsWith "." && word != ".endr" && word != ".endm" &&
        (active || [".else", ".elseif", ".endif"].contains word) then
      barrier no
    if [".if", ".ifb", ".ifnb", ".ifdef", ".ifndef"].contains word then
      let parent := active
      let mut v := false
      if parent then
        let arg := rest1
        if word == ".if" then v := (← StateT.lift (evalExpr (← get).syms arg)) != 0
        else if word == ".ifb" then v := trimS arg == ""
        else if word == ".ifnb" then v := trimS arg != ""
        else if word == ".ifdef" then v := (← get).syms.contains (trimS arg)
        else v := !(← get).syms.contains (trimS arg)
      cond := cond.push (parent && v, parent && v)
      continue
    if word == ".elseif" then
      let parent := (cond.pop).all (·.1)
      if parent && !(cond.back!.2) then
        let v := (← StateT.lift (evalExpr (← get).syms rest1)) != 0
        cond := cond.pop.push (v, v)
      else
        cond := cond.modify (cond.size - 1) (fun (_, t) => (false, t))
      continue
    if word == ".else" then
      let parent := (cond.pop).all (·.1)
      cond := cond.modify (cond.size - 1) (fun (_, t) => (parent && !t, true))
      continue
    if word == ".endif" then
      cond := cond.pop
      continue
    if !active then
      if word == ".macro" then i ← StateT.lift (skipBlock lines i ".macro" ".endm")
      continue
    if word == ".macro" then
      let (_, r1) := firstWord s
      let (nm, r2) := firstWord r1
      let name := String.ofList (nm.toList.reverse.dropWhile (· == ',')).reverse
      let params := (splitParams r2).map parseParam
      let j ← StateT.lift (skipBlock lines i ".macro" ".endm")
      let body := (lines.extract i (j - 1)).toList.map (·.2)
      modify fun st => { st with macros := st.macros.insert (lowerS name) (params, body) }
      i := j
      continue
    if word == ".rept" then
      let n ← StateT.lift (evalExpr (← get).syms rest1)
      let j ← StateT.lift (skipBlock lines i ".rept" ".endr")
      let body := lines.extract i (j - 1)
      for _ in [0:n.toNat] do run body
      i := j
      continue
    if word == ".set" || word == ".equ" then
      match rest1.splitOn "," with
      | nm :: e =>
        let v ← StateT.lift (evalExpr (← get).syms (",".intercalate e))
        mention (trimS nm)
        modify fun st => { st with syms := st.syms.insert (trimS nm) v,
                                   absolute := st.absolute.insert (trimS nm) }
      | [] => throw s!"line {no}: bad {word}"
      continue
    -- labels
    let mut labels : List String := []
    let mut ln := ln
    repeat
      match matchLabel ln with
      | some (l, r) => labels := labels ++ [l]; ln := r
      | none => break
    let s := trimS ln
    defineLabels labels
    if s == "" then
      if !labels.isEmpty then addPending labels
      continue
    let head := String.ofList (((firstWord s).1).toList.reverse.dropWhile (· == ';')).reverse
    match (← get).macros.get? (lowerS head) with
    | some (params, body) =>
      if !labels.isEmpty then addPending labels
      let arg := trimS (String.ofList (s.toList.drop head.length))
      run ((expand params body arg).toArray.map (fun t => (no, t)))
    | none => statement no labels s

/-! ## Encoding of bundles -/

def familyLo (f : Family) : Nat := f.lo

def prioIdx (f : Family) : Nat := (familyPriority.idxOf? f).getD 99

def mnLower (op : String) : String := lowerS (firstWord op).1

def isBranchOp (op : String) : Bool :=
  let m := mnLower op
  ["jmp", "jsr", "rts", "loop_break", "swi"].any fun b => m == b || m.startsWith (b ++ ".")

def hasZX (b : BundleI) : Bool :=
  b.ops.any fun op =>
    let m := mnLower op
    ["rts", "loop_begin", "loop_end", "swbreak", "break", "fnop"].contains m || m.startsWith "rts"

structure Ctx where
  vidx : Std.HashMap (String × String × String) (Array Nat)
  iidx : Std.HashMap (String × String × String) (Array Nat)

def sortCands (syms : Syms) (op : String) (cs : Array Cand) : Array Cand :=
  let sh := symHoles syms op
  let key (c : Cand) : Int × Nat × Nat × Nat :=
    let f := asmForms[c.form]!
    let sw : Nat := if sh.isEmpty then 0 else sh.foldl (fun a h => a + f.symWidth.getD h 0) 0
    (-(sw : Int), prioIdx c.family, f.span, f.specificity)
  let lt (a b : Cand) : Bool :=
    let ka := key a; let kb := key b
    ka.1 < kb.1 || (ka.1 == kb.1 && (ka.2.1 < kb.2.1 || (ka.2.1 == kb.2.1 &&
      (ka.2.2.1 < kb.2.2.1 || (ka.2.2.1 == kb.2.2.1 && ka.2.2.2 < kb.2.2.2)))))
  (cs.toList.mergeSort (fun a b => !lt b a)).toArray

/-- A written `nop` beside real ops: format 1's null op, in the B or else the A slot (observed:
`nop; set.VRAptr …` puts set.VRAptr into A, `set.VRAptr …; nop` into B, `nop; mv g0, 1` is
rejected). Alone it is the S nop of an HW half (its own learned form). -/
def nopCands : Array Cand := #[⟨.B, 0, 0⟩, ⟨.A, 0, 0⟩]

def options (ctx : Ctx) (b : BundleI) (ops : List String) : Except String (List (Array Cand)) :=
  ops.mapM fun op => do
    if mnLower op == "nop" && ops.length > 1 then return nopCands
    let cs := candidates ctx.vidx false b.syms op
    if cs.isEmpty then throw s!"line {b.line}: no encoding for {op.quote}"
    return sortCands b.syms op cs

def isPseudo (ctx : Ctx) (syms : Syms) (op : String) : Bool :=
  let cs := candidates ctx.vidx false syms op
  !cs.isEmpty && cs.all (fun c => c.family == .V && c.code == 0) && mnLower op != "fnop"

/-- The op and S candidate of a bundle that may go into an HW pair (one non-nop op with an S
form). -/
def classifyC (ctx : Ctx) (b : BundleI) : Option (String × Cand) :=
  let ops0 := b.ops.filter (fun o => mnLower o != "nop")
  let ops := if ops0.isEmpty then b.ops.take 1 else ops0
  match ops with
  | [op] =>
    match options ctx b [op] with
    | .ok [cs] =>
      let cs := if (symHoles b.syms op).isEmpty then cs else cs.extract 0 1
      (cs.find? (·.family == .S)).map (op, ·)
    | _ => none
  | _ => none

/-- The S code of a bundle that may go into an HW pair. -/
def classify (ctx : Ctx) (b : BundleI) : Option Nat := (classifyC ctx b).map (·.2.code)

def pickFormat (fams : List Family) : Option Format :=
  let core := fams.filter (fun f => f != .V && f != .Z && f != .X)
  if !core.isEmpty && core.all (· == .S) && !fams.contains .V && fams.count .S == 1 then some .hw
  else
    [Format.f1, .f2, .f3, .f4].find? fun fmt =>
      fams.all (fmt.families.contains ·) && (!core.isEmpty || fmt == .f1) &&
      !(fmt == .f1 && !core.isEmpty && !core.all (fun f => f == .A || f == .B))

/-- First combination (in candidate order) whose families fit one format. -/
partial def firstCombo : List (Array Cand) → List Cand → Option (Format × List Cand)
  | [], acc =>
    let combo := acc.reverse
    let fams := combo.map (·.family)
    let used := fams.filter (fun f => f != .V && f != .Z && f != .X)
    if used.eraseDups.length != used.length then none
    else (pickFormat fams).map (·, combo)
  | o :: os, acc => o.toList.findSome? (fun c => firstCombo os (c :: acc))

/-- The word of a bundle, and each encoded op with its candidate and the bit its code starts at. -/
def encodeBundleP (ctx : Ctx) (b : BundleI) : Except String (Nat × List (String × Cand × Nat)) := do
  let lows := b.ops.map mnLower
  if lows.head? == some "fnop" then
    let mut w := Format.f1.bits <<< 61
    for op in b.ops.drop 1 do
      match (candidates ctx.vidx false b.syms op).find? (fun c => c.family == .Z || c.family == .X) with
      | some c => w := w ||| (c.code <<< c.family.lo)
      | none => pure ()
    return (w, [])
  let real0 := b.ops.filter (fun o => mnLower o != "nop" && !isPseudo ctx b.syms o)
  if real0.isEmpty && b.ops.length > 1 then return (Format.f1.bits <<< 61, [])
  -- nops beside real ops take a slot (nopCands)
  let real := if real0.isEmpty then b.ops.take 1 else b.ops.filter (fun o => !isPseudo ctx b.syms o)
  let opts ← options ctx b real
  match firstCombo opts [] with
  | none => throw s!"line {b.line}: no format for {b.ops}"
  | some (.hw, combo) =>
    let at_ (c : Cand) := if c.family == .S then 2 else c.family.lo
    return (combo.foldl (fun w c => w ||| (c.code <<< at_ c)) (1 <<< 63),
      (real.zip combo).map fun (op, c) => (op, c, at_ c))
  | some (fmt, combo) =>
    return (combo.foldl (fun w c => w ||| (c.code <<< c.family.lo)) (fmt.bits <<< 61),
      (real.zip combo).map fun (op, c) => (op, c, c.family.lo))

def encodeBundle (ctx : Ctx) (b : BundleI) : Except String Nat := (·.1) <$> encodeBundleP ctx b

/-- `set.loop N, START, END` with two labels: END-START in words, plus one. -/
def loopLengths (b : BundleI) (labels : Std.HashMap String Nat) : BundleI :=
  { b with ops := b.ops.map fun op =>
      let mn := (splitOp op).1
      if !["set.loop", "setb.loop", "setc.loop"].contains (lowerS mn) then op else
      let lx := (lexOp false b.syms op).toList
      let syms := lx.filterMap (fun t => match t with | .sym n o => some (n, o) | _ => none)
      match syms with
      | [(n0, o0), (n1, o1)] =>
        match labels.get? n0, labels.get? n1 with
        | some a0, some a1 =>
          let s0 : Int := a0 + o0
          let s1 : Int := a1 + o1
          let n := Int.fdiv (s1 - s0) 8 + 1
          let keep := lx.filter (fun t => match t with | .sym _ _ => false | _ => true)
          let keep := (keep.reverse.dropWhile (· == .p ",")).reverse
          mn ++ " " ++ render (keep ++ [.p ",", .num n])
        | _, _ => op
      | _ => op }
where
  render (lx : List Lexeme) : String := Id.run do
    let mut s := ""
    let mut prev : Option Lexeme := none
    for t in lx do
      let t := match t with
        | .sym n o => .id (if o == 0 then n else n ++ (if o > 0 then "+" else "") ++ toString o)
        | t => t
      match t with
      | .num v =>
        let signPos := match prev with
          | some (.p "]") => true
          | some (.reg _) => true
          | _ => false
        if signPos then s := s ++ (if v ≥ 0 then "+" ++ toString v else "-" ++ toString (-v))
        else s := s ++ (if s.endsWith "," then " " else "") ++ toString v
      | .p q => s := s ++ q
      | .reg n => s := s ++ (if s.endsWith "," then " " else "") ++ n
      | .id n => s := s ++ (if s.endsWith "," then " " else "") ++ n
      | .sym _ _ => pure ()
      prev := some t
    return s

/-! ## Layout and assembly -/

inductive Placed where
  | word (b : BundleI)
  | hw2 (lo hi : BundleI)
  | data (bytes : List UInt8) (rel : List (Nat × String × Int × Nat))
  | align
  | ippu (b : BundleI)

/-- What layout finds besides the placed words: label addresses, `.size` locations (name,
expression, location counter) and `.align` symbols (name, address, padding). -/
structure Marks where
  labels : Std.HashMap String Nat := {}
  sizes : Array (String × String × Nat) := #[]
  aligns : Array (String × Nat × Nat) := #[]

/-- Place the items of one section. -/
def layout (ctx : Ctx) (items : Array Item) : Array (Nat × Placed) × Marks := Id.run do
  -- bundles vspa2-as never packs: delay slots of a branch and anything inside a hardware loop
  let mut nodelay : Std.HashSet Nat := {}
  let mut depth : Int := 0
  let mut shadow : Nat := 0
  for k in [0:items.size] do
    match items[k]! with
    | .barrier _ | .label _ | .size _ _ _ => pure ()
    | .bundle b =>
      if depth != 0 || shadow != 0 then nodelay := nodelay.insert k
      shadow := shadow - 1
      if b.ops.any isBranchOp then shadow := 2
      for op in b.ops do
        let m := mnLower op
        if m == "loop_begin" then depth := depth + 1
        else if m == "loop_end" then depth := depth - 1
    | _ => shadow := 0
  let mut addr := 0
  let mut placed : Array (Nat × Placed) := #[]
  let mut mk : Marks := {}
  let mut i := 0
  while i < items.size do
    match items[i]! with
    | .barrier _ => i := i + 1
    | .label l => mk := { mk with labels := mk.labels.insert l addr }; i := i + 1
    | .size n e _ => mk := { mk with sizes := mk.sizes.push (n, e, addr) }; i := i + 1
    | .align n _ _ sym =>
      let a := if n == 0 then addr else (addr + n - 1) / n * n
      mk := { mk with aligns := mk.aligns.push (sym, addr, a - addr) }
      addr := a
      placed := placed.push (addr, .align); i := i + 1
    | .data bs _ _ rl _ =>
      placed := placed.push (addr, .data bs rl); addr := addr + bs.length; i := i + 1
    | .ippu b =>
      placed := placed.push (addr, .ippu b); addr := addr + 4; i := i + 1
    | .bundle b =>
      let s1 := if !hasZX b && !nodelay.contains i then classify ctx b else none
      let pair := match s1, items[i+1]? with
        | some _, some (.bundle n) =>
          if n.labels.isEmpty && !hasZX n && !nodelay.contains (i + 1) && (classify ctx n).isSome
          then some n else none
        | _, _ => none
      match pair with
      | some n => placed := placed.push (addr, .hw2 b n); addr := addr + 8; i := i + 2
      | none => placed := placed.push (addr, .word b); addr := addr + 8; i := i + 1
  return (placed, mk)

def le (w nbytes : Nat) : List UInt8 := (List.range nbytes).map (fun k => ((w >>> (8 * k)) % 256).toUInt8)

/-- The IPPU word of a bundle, the bits it ORs into the previous word (loop_end), and its ops with
their candidates. -/
def ippuWordP (ctx : Ctx) (b : BundleI) : Except String (Nat × Nat × List (String × Cand)) := do
  let mut w := 0
  let mut prev := 0
  let mut used := []
  for op in b.ops do
    match (candidates ctx.iidx true b.syms op)[0]? with
    | none => throw s!"line {b.line}: no IPPU encoding for {op.quote}"
    | some c =>
      let marks := match records[asmForms[c.form]!.record]? with | some r => r.marksPrevious | none => false
      if marks then prev := prev ||| c.code else w := w ||| c.code
      used := used ++ [(op, c)]
  return (w, prev, used)

def ippuWord (ctx : Ctx) (b : BundleI) : Except String (Nat × Nat) :=
  (fun (w, p, _) => (w, p)) <$> ippuWordP ctx b

/-! ## Relocations -/

/-- A relocation: byte offset of the (64-bit or IPPU 32-bit) word, symbol, ELF type, addend. -/
structure Reloc where
  offset : Nat
  sym : String
  type : Nat
  addend : Int
  /-- Lowest bit of the patched field in the word (orders relocations within a word). -/
  bit : Nat
  deriving Inhabited

/-- vspa2-as relocation types by patched field: (IPPU?, lowest bit in the word, width). Only the
fields the corpus relocates; the addend is the symbol offset in assembler units times `scale`. The last number is the field's size in bytes
for `fitsReloc`. -/
def relocType (ippu : Bool) (bit width : Nat) : Option (Nat × Int × Nat) :=
  match ippu, bit, width with
  | false, 6, 19 => some (4, 2, 3)    -- S field, low half of an HW word
  | false, 35, 19 => some (5, 2, 3)   -- S field, high half (HW) or F3
  | false, 24, 25 => some (8, 4, 4)   -- C field: jmp/jsr target
  | false, 24, 19 => some (13, 2, 3)  -- C field: 19-bit address/immediate
  | false, 2, 32 => some (11, 2, 4)   -- D field: 32-bit immediate
  | false, 34, 19 => some (9, 2, 3)   -- D field: 19-bit address beside a 32-bit immediate
  | true, 4, 16 => some (16, 4, 2)    -- IPPU jsr target
  | _, _, _ => none

/-- Relocations for the symbol operands of `op`, encoded by `c` with its code at bit `base`. -/
def relocsOf (ippu : Bool) (syms : Syms) (offset : Nat) (op : String) (c : Cand) (base : Nat) :
    Except String (List Reloc) := do
  let lx := lexOp ippu syms op
  let holes := lx.toList.filter (fun t => match t with | .p _ => false | _ => true)
  let f := asmForms[c.form]!
  let r := records[f.record]!
  let mut out := []
  for (t, h) in holes.zipIdx do
    if let .sym n o := t then
      match f.operands[h]? with
      | some (.num (some k) _ _ _ _ _ _) =>
        let pos := (r.fields[k]?.map (·.pos)).getD []
        let bit := base + pos.foldl min (pos.headD 0)
        match relocType ippu bit pos.length with
        | some (ty, scale, size) =>
          if !fitsReloc size o then throw s!"the offset {o} in {op.quote} does not fit the field"
          out := out ++ [{ offset, sym := n, type := ty, addend := o * scale, bit }]
        | none => throw s!"no relocation type known for {op.quote} (ippu {ippu}, field bit {bit}, width {pos.length})"
      | _ => throw s!"symbol operand of {op.quote} is not a relocatable field"
  return out

/-- One section: bytes, relocations (by offset, high field first within a word) and marks. -/
structure SecOut where
  bytes : ByteArray
  relocs : Array Reloc
  marks : Marks

def assembleSectionR (ctx : Ctx) (items : Array Item) : Except String SecOut := do
  let (placed, mk) := layout ctx items
  let labels := mk.labels
  let mut buf : Array UInt8 := #[]
  let mut rel : Array Reloc := #[]
  for (addr, p) in placed do
    if buf.size < addr then buf := buf ++ Array.replicate (addr - buf.size) 0
    let mut here : List Reloc := []
    match p with
    | .data bs rl =>
      buf := buf ++ bs.toArray
      for (o, s, a, ty) in rl do here := here ++ [{ offset := addr + o, sym := s, type := ty, addend := a, bit := 0 }]
    | .align => pure ()
    | .ippu b =>
      let (w, prev, used) ← ippuWordP ctx b
      for (op, c) in used do here := here ++ (← relocsOf true b.syms addr op c 0)
      if prev != 0 then
        if buf.size < 4 then throw s!"line {b.line}: loop_end without a previous IPPU bundle"
        let n := buf.size
        let old := (List.range 4).foldl (fun a k => a ||| (buf[n - 4 + k]!.toNat <<< (8 * k))) 0
        let nw := le (old ||| prev) 4
        for k in [0:4] do buf := buf.set! (n - 4 + k) nw[k]!
      buf := buf ++ (le w 4).toArray
    | .hw2 lo hi =>
      let (olo, clo) := (classifyC ctx lo).getD ("", default)
      let (ohi, chi) := (classifyC ctx hi).getD ("", default)
      here := (← relocsOf false lo.syms addr olo clo 2) ++ (← relocsOf false hi.syms addr ohi chi 31)
      buf := buf ++ (le ((1 <<< 63) ||| (chi.code <<< 31) ||| (clo.code <<< 2)) 8).toArray
    | .word b =>
      let b := loopLengths b labels
      let (w, used) ← encodeBundleP ctx b
      for (op, c, base) in used do here := here ++ (← relocsOf false b.syms addr op c base)
      buf := buf ++ (le w 8).toArray
    rel := rel ++ (here.mergeSort (fun x y => x.bit ≥ y.bit)).toArray
  return { bytes := ⟨buf⟩, relocs := rel, marks := mk }

def assembleSection (ctx : Ctx) (items : Array Item) : Except String ByteArray :=
  (·.bytes) <$> assembleSectionR ctx items

/-- Assemble preprocessed source text: the front-end state and each section's output, in order
of first appearance. -/
def assembleFull (text : String) : Except String (St × Array (String × SecOut)) := do
  let lines := (text.splitOn "\n").toArray.zipIdx.map (fun (t, k) => (k + 1, t))
  let ((), st) ← (run lines).run {}
  let ctx : Ctx := { vidx := formIndex false, iidx := formIndex true }
  let mut out := #[]
  for (name, items) in st.secs do
    out := out.push (name, ← assembleSectionR ctx items)
  return (st, out)

/-- Assemble preprocessed source text: (section name, bytes) in order of first appearance, and the
statements that were not understood. -/
def assemble (text : String) : Except String (Array (String × ByteArray) × Array (Nat × String)) := do
  let (st, secs) ← assembleFull text
  return (secs.map fun (n, o) => (n, o.bytes), st.unsupported)

end Vspa.Encode
