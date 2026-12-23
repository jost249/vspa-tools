import VspaModel.Target.Data

/-!
# What a scalar op does with the register it writes

One row per op and number of operands, for the forms of the assembler whose first operand is a `g` or `a` register that the op
writes. Every row is measured on the instruction-set simulator (214 forms). Not measured on silicon.
-/

namespace Vspa.Timing

/-- `reads`: the result depends on the old value of the target (`sub g3, 1`), which the op takes in its own bundle like any other source. `free`:
it does not. An op with a condition that is false writes nothing: a load on its way into the target lands as if the op were not there. So a
condition alone makes no reader of the target. -/
inductive OldValue where
  | free | reads
  deriving BEq, Repr

/-- Op (without the letter of its slot and without suffixes), number of operands (0: any; every register before the address is a
target), what it does with the old value, and the bundle from which the result is seen. The extrema engine's latency depends on its
configuration (rule T17-xtrm-use). Two results come one bundle later than their row says: `mv.w`/`mv.h g, [rS0]` and `mvip` from the slow
range of the IP registers (rules T17-vra-read-use, T17-mvip-slow). -/
def targetRows : List (String × Nat × OldValue × Nat) := [
  ("add", 2, .reads, 1), ("add", 3, .free, 1), ("sub", 2, .reads, 1), ("sub", 3, .free, 1), ("rsub", 2, .reads, 1),
  ("and", 2, .reads, 1), ("and", 3, .free, 1), ("or", 2, .reads, 1), ("or", 3, .free, 1), ("xor", 2, .reads, 1), ("xor", 3, .free, 1),
  ("mpy", 2, .reads, 4), ("mpy", 3, .free, 4), ("div", 2, .reads, 7), ("div", 3, .free, 7), ("mod", 2, .reads, 7), ("mod", 3, .free, 7),
  ("lfsr", 2, .reads, 1), ("log2", 2, .free, 2), ("abs", 2, .free, 1), ("not", 2, .free, 1), ("ff1", 2, .free, 1),
  ("fix2float", 2, .free, 1), ("float2fix", 2, .free, 1), ("floatx2n", 3, .free, 1),
  ("sl", 3, .free, 1), ("sr", 3, .free, 1), ("bclr", 3, .free, 1), ("bset", 3, .free, 1),
  ("mv", 2, .free, 1), ("mvh", 2, .free, 1), ("mvip", 2, .free, 1), ("mvip", 3, .free, 1),
  ("ld", 2, .free, 4), ("ldh", 2, .free, 4), ("ldm", 0, .free, 4), ("popm", 0, .free, 4), ("xtrm", 0, .free, 1)]

/-- An op that is written with the letter of its slot in lower case. -/
def slotted : List String := ["adds", "addd", "ands", "subs", "subd", "mvs", "mvb", "mvd", "lds", "ldhs"]

def unslot (stem : String) : String := if slotted.contains stem then (stem.dropEnd 1).toString else stem

def targetRow (stem : String) (n : Nat) : Option (OldValue × Nat) :=
  (targetRows.find? fun (s, k, _) => s == stem && (k == 0 || k == n)).map fun (_, _, t, l) => (t, l)

/-- The registers `op ops` writes as targets: the first operand, of `ldm`, `popm` and `xtrm` every one before the address. -/
def isMany (stem : String) : Bool := (targetRows.find? (·.1 == stem)).any (·.2.1 == 0)

/-- Does the op use the old value of its target? An op without a row (none of the assembler's forms, by the check below) counts as a
reader. -/
def readsTarget (stem : String) (n : Nat) : Bool := (targetRow stem n).all (·.1 == .reads)

/-- Ops whose first operand is a register that they only read. -/
def onlyReads (stem : String) : Bool :=
  stem.startsWith "st" || ["cmp", "cmps", "btst", "jmp", "jsr", "set", "setb", "fill", "rd", "wr", "pushm"].contains stem

/-- The forms of the assembler that write a `g` or `a` register and have no row. -/
def noRow : List String := Id.run do
  let mut out := []
  for f in Target.asmForms do
    let stem := unslot ((f.mnemonic.splitOn ".").headD "")
    let isReg := match f.operands.head? with
      | some (.table _ ((r, _) :: _)) => r.startsWith "g" || r.startsWith "a" && !r.startsWith "as"
      | _ => false
    if f.skeleton.startsWith "%" && isReg && !onlyReads stem then
      if (targetRow stem (f.skeleton.splitOn ",").length).isNone then out := s!"{f.mnemonic} {f.skeleton}" :: out
  return out

/-- info: [] -/
#guard_msgs in #eval noRow

end Vspa.Timing
