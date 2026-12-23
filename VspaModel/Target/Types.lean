/-
The VSPA2 target description, as data (the role LLVM's TableGen `.td` files play).

Two layers, as in LLVM's MC layer:
* `Record` — an *encoding*: one family-local opcode pattern (`fixed`) plus operand fields, each a
  list of bit positions. This is what the encoder/decoder (`VspaModel/Encode/Record.lean`) work on;
  an instruction is a record plus one raw value per field (`Encode.Insn`).
* `AsmForm` — an *assembler spelling* of a record (LLVM: the AsmString plus InstAliases): mnemonic,
  operand shape, and how each written operand becomes a field value (register/keyword tables,
  immediate transforms and legal ranges, register-class combinations).

All of it is generated from the measured encodings (`encoding/vspa2_insns.json`,
`encoding/ippu_insns.json`) by `encoding/gen_lean.py` into `VspaModel/Target/Data.lean`; the
bundle/slot rules below were measured the same way (docs/ENCODING.md).
-/
import VspaModel.Basic

namespace Vspa.Target

/-- Opcode families: the slots of a VCPU bundle word (docs/ENCODING.md §1), plus `I` for the
32-bit IPPU words. -/
inductive Family where
  | A | B | C | D | S | V | Z | X | I
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Width of a family-local code in bits. -/
def Family.width : Family → Nat
  | .A => 19 | .B => 17 | .C => 36 | .S => 29 | .D => 58 | .V => 22 | .Z => 2 | .X => 1 | .I => 32

/-- Lowest word bit of the family's slot in a full (non-HW) VCPU word. `S` sits at 31 in format 3
and at 2 (lower half) / 31 (upper half) in an HW pair. -/
def Family.lo : Family → Nat
  | .A => 24 | .B => 43 | .C => 24 | .D => 2 | .V => 2 | .Z => 0 | .X => 60 | .S => 31 | .I => 0

/-- The execution unit a family issues to. `V` ops run on the vector AU, `I` on the IPPU,
everything else on the VCPU (Evidence: assumed from the family layout and mnemonics). -/
inductive ExecUnit where
  | vcpu | au | ippu
  deriving Repr, BEq, DecidableEq, Inhabited

def Family.unit : Family → ExecUnit
  | .V => .au
  | .I => .ippu
  | _ => .vcpu

/-- VCPU word formats: bits 63..61. `hw` (bit 63 set) holds two S codes (an HW pair). -/
inductive Format where
  | f1 | f2 | f3 | f4 | hw
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Bits 63..61 of formats 1–4. -/
def Format.bits : Format → Nat
  | .f1 => 3 | .f2 => 2 | .f3 => 1 | .f4 => 0 | .hw => 4

/-- Families a format word can carry (Z and X are the always-present special slots). -/
def Format.families : Format → List Family
  | .f1 => [.A, .B, .V, .Z, .X]
  | .f2 => [.C, .V, .Z, .X]
  | .f3 => [.S, .V, .Z, .X]
  | .f4 => [.D, .Z, .X]
  | .hw => [.S, .Z]

/-- vspa2-as's preference when an op has encodings in several families (observed). -/
def familyPriority : List Family := [.B, .A, .S, .C, .D, .V, .Z, .X]

/-- One operand field of an encoding: value bit `i` goes to family-local bit `pos[i]`.
`allowed`, when present, lists the field values the decoder accepts (register/keyword fields). -/
structure Field where
  pos : List Nat
  allowed : Option (List Nat) := none
  deriving Repr, BEq, Inhabited

/-- One encoding (LLVM: an instruction record with its `Inst{..}` bit assignments). -/
structure Record where
  /-- Unique name, `<family>_<first spelling>_<n>`. -/
  name : String
  family : Family
  /-- Opcode bits; zero under every field. -/
  fixed : Nat
  fields : List Field
  isBranch : Bool := false
  mayLoad : Bool := false
  mayStore : Bool := false
  /-- IPPU `loop_end`: the code is ORed into the *previous* IPPU word. -/
  marksPrevious : Bool := false
  deriving Repr, Inhabited

/-- How one written operand (a "hole" of the operand skeleton) becomes a field value. -/
inductive Operand where
  /-- Register or keyword: name (lower case for keywords) → field value (`none`: no bits, only
  the name is checked). -/
  | table (field : Option Nat) (entries : List (String × Nat))
  /-- One register of a register list: its bit is ORed into the field. -/
  | regset (field : Option Nat) (entries : List (String × Nat))
  /-- Immediate `v`: `x = v` (or `log2 v`), legal if `lo ≤ v ≤ hi` and `2^step ∣ x`; field value
  `((x >>> step) - offset) mod 2^width XOR xorc`. `field = none`: checked, but encodes nothing. -/
  | num (field : Option Nat) (log2 : Bool) (step : Nat) (offset : Int) (lo hi : Int) (xorc : Nat)
  /-- Accepted and ignored. -/
  | ignore
  deriving Repr, Inhabited

/-- One assembler spelling of a record. -/
structure AsmForm where
  /-- Lower-case mnemonic, operand skeleton (`%` register, `#` number, `@` keyword) and
  register-class signature: the lookup key of the assembler (encoding/lex.py, `Encode/Lex.lean`). -/
  mnemonic : String
  skeleton : String
  sig : String
  record : Nat
  operands : List Operand
  /-- Register-class combinations this spelling was seen accepting: (holes, allowed class tuples). -/
  combos : Option (List Nat × List (List String)) := none
  /-- Candidate ordering of vspa2-as (asm.py `bundle_options`): bits a relocated operand gets per
  hole, sum of immediate ranges, sum of table sizes. -/
  symWidth : List Nat := []
  span : Nat := 0
  specificity : Nat := 0
  deriving Repr, Inhabited

end Vspa.Target
