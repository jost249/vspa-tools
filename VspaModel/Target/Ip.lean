/-
The VCPU's IP-register space, as the machine semantics needs it.

`mvip` addresses IP registers by *word index* (byte offset / 4, ISA 09 §14.2). The machine does
not know what any register means: reads are answered by the environment, writes go to a log
(`Machine.St.ipRead`, `Machine.St.ipLog`). What it takes from the target is only the shape of the
space: how many word indices there are, and which indices are slow reads.

No register numbers or names live here; a consumer (the multi-core side, a harness) brings its
own map of the registers it gives meaning to.
-/
import VspaModel.Basic

namespace Vspa.Target

structure IpSpace where
  /-- Word indices `0 … words − 1`. -/
  words : Nat
  /-- The slow-read range, word indices `slowLo … slowHi`: a `mvip` read of it updates `gX`
  two bundles later instead of one. -/
  slowLo : Nat
  slowHi : Nat
  deriving Repr, Inhabited

def IpSpace.slow (sp : IpSpace) (i : Nat) : Bool := sp.slowLo ≤ i && i ≤ sp.slowHi

/-- VSPA2 (LA9310, 16 AU). `words`: the 9-bit index field of every `mvip` form (Target/Data.lean,
operand range 0..511; checked against the forms in `Target/IpCheck.lean`). The slow range:
byte offsets 0x100..0x3FF (📋 ISA 09 §14.1), word indices 0x40..0xFF; seen on silicon (a
slow status read used in the next bundle got the stale register) and on
the ISS (🧪 2026-12-21, indices 0x40, 0x41, 0x80: the old gX at +1, the new value at +2). -/
def vspa2Ip : IpSpace := { words := 512, slowLo := 0x40, slowHi := 0xFF }

end Vspa.Target
