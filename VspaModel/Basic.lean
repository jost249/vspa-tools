/-
Shared core types of the VSPA2 model. Every other module builds on these;
change them only together with all users.
-/

namespace Vspa

/-- A 32-bit VCPU word (scalar registers, DMEM words, raw fp32 bit patterns). -/
abbrev Word := BitVec 32

/-- A 16-bit half-word (`half_fixed` Q15 / SM16 / half lanes). -/
abbrev Half := BitVec 16

/-- Raw IEEE-754 binary32 bit pattern as the AU sees it. No `Float` anywhere:
Lean's `Float` is binary64 with round-to-nearest, the AU truncates. -/
abbrev F32 := BitVec 32

/-- Where a fact in the model comes from. -/
inductive Evidence where
  /-- Stated by the ISA manual (`vspa2-isa-ref/vspa_isa/<file>`, section). -/
  | manual (ref : String)
  /-- Measured on the ccssim2 ISS (cite repo/commit or oracle run). -/
  | iss (ref : String)
  /-- Measured on silicon (board, date). -/
  | silicon (ref : String)
  /-- Assumed, not yet checked. -/
  | assumed (why : String)
  deriving Repr, BEq, Inhabited

/-! ## Syntax of hand-written `.sx` (assembler level, after the C preprocessor) -/

/-- One instruction as written: mnemonic (with dotted suffixes, e.g. `ld.laddr`)
and its comma-separated operands as raw strings. -/
structure SxInsn where
  mnemonic : String
  operands : List String
  deriving Repr, BEq, Inhabited

/-- One VLIW bundle = one source line of instructions separated by `;`. -/
structure Bundle where
  /-- 1-based source line. -/
  line   : Nat
  labels : List String := []
  insns  : List SxInsn
  deriving Repr, BEq, Inhabited

/-- A `.sx` text section in program order: bundles plus assembler directives dropped. -/
structure SxProgram where
  file    : String
  bundles : Array Bundle
  deriving Repr, Inhabited

/-! ## Diagnostics (shared by the parser and the checker) -/

inductive Severity where
  | error | warning | info
  deriving Repr, BEq, Inhabited

structure Diag where
  file     : String
  line     : Nat
  /-- Stable rule id, e.g. `T1-rd-au-lag`; listed in docs/RULES.md. -/
  rule     : String
  severity : Severity
  msg      : String
  deriving Repr, Inhabited

def Diag.render (d : Diag) : String :=
  let sev := match d.severity with
    | .error => "error" | .warning => "warning" | .info => "info"
  s!"{d.file}:{d.line}: {sev}[{d.rule}]: {d.msg}"

end Vspa
