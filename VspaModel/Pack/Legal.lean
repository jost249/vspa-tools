/-
Bundle legality: which operations can share one instruction word.

A VCPU bundle is a set of micro-ops that share one 64-bit word. It is *legal* if every op can be
given one of its encodings (`Encode.candidates`) such that

* the families fit one word format (`pickFormat`: at most one op per core family A/B/C/S/D, F1
  only with A/B, no V op in F4 or an HW half);
* the V ops do not share a V *sub-field* (below);
* at most one Z op (`rts`, `loop_begin`: one 2-bit field) and one X op;
* beside `fnop` only Z/X ops (`fnop; rts`, `rts; fnop`);
* a written `nop` beside real ops is format 1's null op and takes the B or else the A slot
  (`Encode.nopCands`, also what the assembler does);
* R1: an op that writes the vector register through `[rV]` (`fill.*`, `mv.w [rV], …`) shares no
  bundle with a store or a V `wr`; R2: an A-unit memory access whose base register is `a4` or
  higher shares no bundle with a B-unit move between two a/g registers (vspa2-as: "not allowed to
  be in the same packet"; both rules fit every probe, 0 exceptions);
* one `fnop`, one `loop_end`;
* an op with a symbol operand uses its widest encoding (what vspa2-as does; the relocation needs
  it).

V sub-fields. The V slot (22 bits) is a row of independent sub-fields (AU op, SAU op, write
mode, load/commit, read ports, …). They are derived from the target description: two V bits
belong to one sub-field when some V encoding fixes both, or both lie in one operand field whose
values are not one-hot. A V op occupies the sub-fields its own bits and its non-one-hot fields
touch. Measured: on all 2628 pairs of the 73 V ops of the corpus (`fnop` aside), "no shared
sub-field" agrees with vspa2-as ("accepts, and the word is the OR of both codes, codes disjoint")
in every case.
-/
import VspaModel.Encode.Asm

namespace Vspa.Pack

open Vspa.Target Vspa.Encode

/-! ## V sub-fields, from the target description -/

def bitsOf (m : Nat) (w : Nat) : List Nat := (List.range w).filter fun i => m.testBit i

/-- A field whose legal values are all single bits (a port or register list): each value is its
own resource. -/
def _root_.Vspa.Target.Field.oneHot (f : Field) : Bool :=
  match f.allowed with
  | some vs => !vs.isEmpty && vs.all fun v => v != 0 && (v &&& (v - 1)) == 0
  | none => false

/-- Bits a V record ties together: its fixed 1-bits and every non-one-hot field. -/
def _root_.Vspa.Target.Record.vTied (r : Record) : List Nat :=
  bitsOf r.fixed 22 ++ (r.fields.filter (!·.oneHot)).flatMap (·.pos)

/-- Merge groups that share an element, until none do. -/
partial def mergeGroups (gs : List (List Nat)) : List (List Nat) :=
  let step : List (List Nat) → List (List Nat) := fun gs =>
    gs.foldl (fun acc g =>
      let (touch, rest) := acc.partition fun h => h.any g.contains
      rest ++ [(touch.flatten ++ g).eraseDups]) []
  let gs' := step gs
  if gs'.length == gs.length then gs' else mergeGroups gs'

/-- The V sub-fields (bit positions), from all V records. -/
def vSubfields : List (List Nat) :=
  let seed := (List.range 22).map fun i => [i]
  (((mergeGroups (seed ++ (records.toList.filter (·.family == .V)).map Record.vTied)).filter
    (!·.isEmpty)).map
    (·.mergeSort (· ≤ ·))).mergeSort (fun a b => a.headD 0 ≤ b.headD 0)

def subfieldOf (b : Nat) : Nat := (vSubfields.findIdx? (·.contains b)).getD 99

/-- Sub-fields a V candidate occupies: those of its code's 1-bits and of its non-one-hot fields. -/
def vUse (c : Cand) : List Nat :=
  let r := records[asmForms[c.form]!.record]!
  ((bitsOf c.code 22 ++ (r.fields.filter (!·.oneHot)).flatMap (·.pos)).map subfieldOf).eraseDups

/-! ## Ops and bundles -/

/-- A micro-op for the packetizer: its text and its candidate encodings (assembler order; only
the widest ones if it has a symbol operand). -/
structure MOp where
  text : String
  cands : List Cand
  isNop : Bool
  isFnop : Bool
  /-- No bits of its own (`loop_end`): legal beside anything. -/
  isPseudo : Bool
  /-- Writes the vector register through `[rV]` (`fill.*`, `mv.{h,w,d,q} [rV], …`). -/
  rvWrite : Bool
  /-- A memory access (its encodings' records say so). -/
  store : Bool
  /-- Address register of the `[aN …]` operand, if any. -/
  base : Option Nat
  /-- A register move between two a/g registers (`mv g0, a4`, `mvB a1, a2`). -/
  gpMove : Bool
  deriving Inhabited

/-- Operands of an op's text (after the mnemonic, split at top-level commas). -/
def argsOf (op : String) : List String :=
  match (trimS op).splitOn " " with
  | [] | [_] => []
  | _ :: rest => ((" ".intercalate rest).splitOn ",").map trimS

/-- `a7` / `g3` style register name → (letter, number). -/
def regName (t : String) : Option (Char × Nat) :=
  match t.toList with
  | c :: ds => if (c == 'a' || c == 'g') && !ds.isEmpty && ds.all Char.isDigit then
      some (c, (String.ofList ds).toNat!) else none
  | [] => none

/-- The address register inside the first `[ … ]` operand (`[a4]+1`, `[ a12 - 6]`). -/
def baseReg (op : String) : Option Nat :=
  match op.splitOn "[" with
  | _ :: inner :: _ =>
    let cs := (inner.toList.dropWhile (· == ' '))
    match cs with
    | 'a' :: ds | 'A' :: ds =>
      let n := ds.takeWhile Char.isDigit
      if n.isEmpty then none else some (String.ofList n).toNat!
    | _ => none
  | _ => none

def mkOp (ctx : Ctx) (syms : Syms) (op : String) : MOp :=
  let m := mnLower op
  let cs := sortCands syms op (candidates ctx.vidx false syms op)
  let sh := symHoles syms op
  let wid (c : Cand) : Nat := sh.foldl (fun a h => a + (asmForms[c.form]!.symWidth.getD h 0)) 0
  let best := cs.foldl (fun a c => max a (wid c)) 0
  let cs := if sh.isEmpty then cs else cs.filter (wid · == best)
  let args := argsOf op
  let rv := match args with
    | t :: _ => (mnLower op).startsWith "fill." ||
        (["mv.h", "mv.w", "mv.d", "mv.q"].contains m && (t.toLower == "[rv]"))
    | [] => false
  { text := op, cands := cs.toList, isNop := m == "nop", isFnop := m == "fnop",
    isPseudo := isPseudo ctx syms op, rvWrite := rv,
    store := cs.any fun c => records[asmForms[c.form]!.record]!.mayStore,
    base := if cs.any (fun c => let r := records[asmForms[c.form]!.record]!; r.mayLoad || r.mayStore)
      then baseReg op else none,
    gpMove := (m == "mv" || m == "mvb") && args.length == 2 && args.all (regName · |>.isSome) }

def coreFam (f : Family) : Bool := f != .V && f != .Z && f != .X

/-- The V `wr` sub-field (write to the vector register file). -/
def wrSubfield : Nat := subfieldOf 7

/-- Operand-dependent packing rules (measured, see the header):
* R1: a `[rV]` write shares no bundle with a store or a V `wr`;
* R2: an A-unit memory access with base register `a4` or higher shares no bundle with a B-unit
  move between two a/g registers. -/
def pairOk (x y : MOp × Cand) : Bool :=
  let r1 (p q : MOp × Cand) := p.1.rvWrite &&
    (q.1.store || (q.2.family == .V && (vUse q.2).contains wrSubfield))
  let r2 (p q : MOp × Cand) := p.2.family == .A && (p.1.base.getD 0) ≥ 4 &&
    q.2.family == .B && q.1.gpMove
  !(r1 x y || r1 y x || r2 x y || r2 y x)

/-- One encoding choice per op is legal together. -/
def comboOk (xs : List (MOp × Cand)) : Bool :=
  let cs := xs.map (·.2)
  let fams := cs.map (·.family)
  let core := fams.filter coreFam
  let vs := (cs.filter (·.family == .V)).map vUse
  core.eraseDups.length == core.length &&
  (pickFormat fams).isSome &&
  fams.count .Z ≤ 1 && fams.count .X ≤ 1 &&
  (vs.flatten.eraseDups.length == vs.flatten.length) &&
  xs.zipIdx.all fun (x, i) => xs.zipIdx.all fun (y, j) => i ≥ j || pairOk x y

/-- Some choice of encodings, one per op, is legal (search in assembler order). -/
def anyCombo : List MOp → List (MOp × Cand) → Bool
  | [], acc => comboOk acc
  | o :: os, acc => o.cands.any fun c => anyCombo os ((o, c) :: acc)

/-- Bundle legality (see the header). -/
def legalBundle (ops : List MOp) : Bool :=
  let real := ops.filter fun o => !o.isNop && !o.isPseudo
  -- one `fnop`, one `loop_end` (each its own fixed slot)
  (ops.filter (·.isFnop)).length ≤ 1 && (ops.filter (·.isPseudo)).length ≤ 1 &&
  -- of `nop`s alone, at most the two core slots
  !(real.isEmpty && (ops.filter (·.isNop)).length > 2) &&
  -- a written `nop` beside real ops is format 1's null op in the B or A slot (`nopCands`)
  let ops := if real.isEmpty then [] else
    (ops.filter (!·.isPseudo)).map fun o => if o.isNop then { o with cands := nopCands.toList } else o
  if ops.any (·.isFnop) then
    -- one Z op and one X op beside it
    let one (f : Family) : Bool := (ops.filter fun o => !o.isFnop && o.cands.any (·.family == f)).length ≤ 1
    one .Z && one .X && ops.all fun o => o.isFnop || o.cands.any fun c => c.family == .Z || c.family == .X
  else (ops.all (!·.cands.isEmpty)) && anyCombo ops []

end Vspa.Pack
