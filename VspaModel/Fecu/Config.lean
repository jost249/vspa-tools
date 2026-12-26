import VspaModel.Fecu.Coding
/-
The FECU's registers and fields as data, and the rules that a correct command obeys (docs/FECU.md). A command is the content of
the registers at the write of `CTRL`. `violations` names the rules that it breaks; `accepts` is the check. The model covers
commands that do a whole block at once (first and last symbol together), one stream, immediate start. A rule refuses what is
known to be wrong, and also what nobody has seen to be right.
-/

namespace Vspa.Fecu

inductive Reg
  | config | sizes | numPad | puncMask | bccConfig | ldpcConfig | ldpcSizes | extraShort | extraRep | bypass | scrambler
  | readCount | src | dst | saveRestore | ctrl
  deriving DecidableEq, Repr

namespace Reg
def all : List Reg := [config, sizes, numPad, puncMask, bccConfig, ldpcConfig, ldpcSizes, extraShort, extraRep, bypass, scrambler,
  readCount, src, dst, saveRestore, ctrl]
/-- Byte offset in the VSPA's register space; `mvip` takes a quarter of it. -/
def offset : Reg → Nat
  | config => 0x300 | sizes => 0x304 | numPad => 0x308 | puncMask => 0x30C | bccConfig => 0x310 | ldpcConfig => 0x314
  | ldpcSizes => 0x318 | extraShort => 0x31C | extraRep => 0x320 | bypass => 0x324 | scrambler => 0x328 | readCount => 0x32C
  | src => 0x330 | dst => 0x334 | saveRestore => 0x354 | ctrl => 0x358
end Reg

/-- The registers' contents, 32 bits each. -/
abbrev Regs := Reg → Nat

/-- A field: `width` bits from bit `lo` on. -/
structure Field where
  reg : Reg
  lo : Nat
  width : Nat
  deriving DecidableEq, Repr

def Field.get (f : Field) (s : Regs) : Nat := s f.reg / 2 ^ f.lo % 2 ^ f.width

namespace Field
def encode : Field := ⟨.config, 0, 1⟩
def ldpc : Field := ⟨.config, 1, 1⟩
def clearPending : Field := ⟨.config, 2, 1⟩
def swReset : Field := ⟨.config, 3, 1⟩
def modulation : Field := ⟨.config, 4, 3⟩
def bandwidth : Field := ⟨.config, 8, 4⟩
def streams : Field := ⟨.config, 12, 4⟩
def bccEncoders : Field := ⟨.config, 16, 4⟩
def stride : Field := ⟨.config, 24, 6⟩
def transposeEn : Field := ⟨.config, 30, 1⟩
def dataBits : Field := ⟨.sizes, 0, 16⟩
def codedBits : Field := ⟨.sizes, 16, 16⟩
def padBits : Field := ⟨.numPad, 0, 16⟩
def puncture : Field := ⟨.puncMask, 0, 32⟩
def punctureLength : Field := ⟨.bccConfig, 0, 5⟩
def startState : Field := ⟨.bccConfig, 16, 6⟩
def endState : Field := ⟨.bccConfig, 24, 6⟩
def repeatEn : Field := ⟨.ldpcConfig, 0, 1⟩
def blockLength : Field := ⟨.ldpcConfig, 4, 2⟩
def rate : Field := ⟨.ldpcConfig, 8, 2⟩
def maxIterations : Field := ⟨.ldpcConfig, 16, 8⟩
def shortBits : Field := ⟨.ldpcSizes, 0, 11⟩
def repBits : Field := ⟨.ldpcSizes, 16, 16⟩
def noInterleaver : Field := ⟨.bypass, 0, 1⟩
def noViterbi : Field := ⟨.bypass, 1, 1⟩
def noBccEncoder : Field := ⟨.bypass, 2, 1⟩
def noScrambler : Field := ⟨.bypass, 3, 1⟩
def noLdpcEncoder : Field := ⟨.bypass, 4, 1⟩
def noLdpcDecoder : Field := ⟨.bypass, 5, 1⟩
def noDmemInterface : Field := ⟨.bypass, 6, 1⟩
def seed : Field := ⟨.scrambler, 0, 7⟩
def mode11b : Field := ⟨.scrambler, 8, 1⟩
def readBits : Field := ⟨.readCount, 0, 16⟩
def srcAddr : Field := ⟨.src, 0, 24⟩
def srcKeep : Field := ⟨.src, 24, 8⟩
def dstAddr : Field := ⟨.dst, 0, 24⟩
def dstRepeat : Field := ⟨.dst, 24, 8⟩
def startType : Field := ⟨.ctrl, 0, 2⟩
def queueOutput : Field := ⟨.ctrl, 2, 1⟩
def firstSymbol : Field := ⟨.ctrl, 4, 1⟩
def beforeLast : Field := ⟨.ctrl, 5, 1⟩
def lastSymbol : Field := ⟨.ctrl, 6, 1⟩
end Field

open Field

/-- The four standard puncture patterns: length and mask, for the rates 1/2, 2/3, 3/4, 5/6. -/
def punctures : List (Nat × Nat) := [(2, 0x3), (4, 0x7), (6, 0x27), (10, 0x267)]

/-- The code of an LDPC command. -/
def codeOf (s : Regs) : Option Code := code? (blockLength.get s) (rate.get s)

/-- Coded bits of an encode, before the interleaver; 0 for a command that no rule accepts. -/
def codedLen (s : Regs) : Nat :=
  if ldpc.get s = 1 then
    match codeOf s with
    | some C => dataBits.get s / (C.k - shortBits.get s) * (C.n - shortBits.get s)
    | none => 0
  else 2 * dataBits.get s / punctureLength.get s * (kept (puncture.get s) (punctureLength.get s)).length

/-- Bits that a command writes: what `DMEM_WRITE_COUNT` must show afterwards. -/
def outLen (s : Regs) : Nat :=
  if encode.get s = 1 then codedBits.get s else if ldpc.get s = 1 then dataBits.get s else dataBits.get s - padBits.get s

inductive Seen | iss | chip | both
  deriving DecidableEq, Repr

/-- A rule: what it demands of which commands, and where a violation was seen to do harm (`docs/FECU.md` has the details).
`none`: not known to do harm, refused because nobody has seen it work. -/
structure Rule where
  name : String
  seen : Option (Seen × String)
  /-- The registers that `ok` looks at (`rules_reads`). -/
  reads : List Reg
  ok : Regs → Bool

/-- Half-words that a command reads: packed bits, or one byte for each soft bit of a decode. -/
def readHalves (s : Regs) : Nat := if encode.get s = 1 then (readBits.get s + 15) / 16 else (readBits.get s + 1) / 2
def writeHalves (s : Regs) : Nat := (outLen s + 15) / 16

/-- The FECU's view of the data memory, in half-words: 64 KB. -/
def dmemHalves : Nat := 2 ^ 15

/-- Commands of any kind. -/
def common : List Rule := [
  ⟨"no-reset", some (.iss, "2026-12-23"), [.config], fun s => swReset.get s = 0⟩,
  ⟨"no-clear-pending", none, [.config], fun s => clearPending.get s = 0⟩,
  ⟨"immediate-start", some (.iss, "2026-12-23"), [.ctrl], fun s => startType.get s = 0⟩,
  -- a convolutional decode without the first-symbol flag gives wrong bits on the chip and crashes the ISS, one without the last writes nothing on either
  ⟨"whole-block", some (.both, "2026-11-22"), [.ctrl], fun s => firstSymbol.get s = 1 ∧ lastSymbol.get s = 1 ∧ beforeLast.get s = 0⟩,
  ⟨"no-trigger", none, [.ctrl], fun s => s .ctrl / 2 ^ 7 = 0 ∧ (s .ctrl / 2 ^ 3) % 2 = 0⟩,
  ⟨"one-stream", some (.iss, "2026-12-23"), [.config], fun s => streams.get s = 1⟩,
  ⟨"no-transpose", some (.iss, "2026-12-23"), [.config], fun s => transposeEn.get s = 0⟩,
  ⟨"no-stride", none, [.config], fun s => stride.get s = 0⟩,
  ⟨"no-context", none, [.saveRestore], fun s => s .saveRestore = 0⟩,
  ⟨"whole-words", some (.iss, "2026-12-23"), [.src, .dst], fun s => srcKeep.get s = 0 ∧ dstRepeat.get s = 0⟩,
  ⟨"dmem-interface", some (.chip, "2026-08-23"), [.bypass], fun s => noDmemInterface.get s = 0⟩,
  -- an address may be odd; output over the input is right on the ISS, which does a whole command at once
  ⟨"buffers", none, [.src, .dst, .config, .readCount, .sizes, .numPad], fun s => srcAddr.get s + readHalves s ≤ dmemHalves ∧ dstAddr.get s + writeHalves s ≤ dmemHalves ∧
    (srcAddr.get s + readHalves s ≤ dstAddr.get s ∨ dstAddr.get s + writeHalves s ≤ srcAddr.get s)⟩]

def ldpcCommon : List Rule := [
  ⟨"ldpc-code", some (.iss, "2026-12-23"), [.ldpcConfig], fun s => (codeOf s).isSome⟩,
  ⟨"ldpc-no-repetition", some (.iss, "2026-12-23"), [.ldpcConfig, .ldpcSizes, .extraShort, .extraRep], fun s =>
    repeatEn.get s = 0 ∧ repBits.get s = 0 ∧ s .extraShort = 0 ∧ s .extraRep = 0⟩,
  ⟨"no-bcc-encoder", none, [.config], fun s => bccEncoders.get s = 0⟩]

def bccCommon : List Rule := [
  ⟨"one-bcc-encoder", some (.iss, "2026-12-23"), [.config], fun s => bccEncoders.get s = 1⟩]

def encodeCommon : List Rule := [
  ⟨"read-count", some (.iss, "2026-12-23"), [.readCount, .sizes], fun s => readBits.get s = dataBits.get s ∧ 0 < dataBits.get s⟩,
  ⟨"scrambler-seed", some (.iss, "2026-12-23"), [.bypass, .scrambler], fun s => noScrambler.get s = 1 ∨ (seed.get s ≠ 0 ∧ mode11b.get s = 0)⟩,
  ⟨"coded-bits", some (.iss, "2026-12-23"), [.sizes, .config, .ldpcConfig, .ldpcSizes, .bccConfig, .puncMask], fun s => codedBits.get s = codedLen s⟩,
  -- also with the interleaver off: the output is cut to whole groups of the modulation field
  ⟨"modulation-groups", some (.iss, "2026-12-23"), [.config, .sizes], fun s =>
    match bitsPerCarrier (modulation.get s) with
    | some bp => codedBits.get s % max 1 (bp / 2) = 0
    | none => false⟩]

def ldpcEncode : List Rule := [
  ⟨"ldpc-encoder-on", some (.iss, "2026-12-23"), [.bypass], fun s => noLdpcEncoder.get s = 0⟩,
  ⟨"ldpc-whole-codewords", some (.iss, "2026-12-23"), [.ldpcSizes, .sizes, .ldpcConfig], fun s =>
    match codeOf s with
    | some C => shortBits.get s < C.k ∧ dataBits.get s % (C.k - shortBits.get s) = 0
    | none => false⟩,
  ⟨"tone-mapping-size", some (.iss, "2026-12-23"), [.bypass, .config, .sizes], fun s => noInterleaver.get s == 1 ||
    match tone? (bandwidth.get s) (modulation.get s) with
    | some T => T.size = codedBits.get s
    | none => false⟩]

def bccEncode : List Rule := [
  ⟨"bcc-encoder-on", some (.iss, "2026-12-23"), [.bypass], fun s => noBccEncoder.get s = 0⟩,
  ⟨"puncture-pattern", some (.both, "2026-11-22"), [.bccConfig, .puncMask], fun s => (punctureLength.get s, puncture.get s) ∈ punctures⟩,
  ⟨"puncture-periods", none, [.sizes, .bccConfig], fun s => 2 * dataBits.get s % punctureLength.get s = 0⟩,
  ⟨"bcc-zero-states", some (.iss, "2026-12-23"), [.bccConfig], fun s => startState.get s = 0 ∧ endState.get s = 0⟩,
  ⟨"tail-fits", some (.iss, "2026-12-23"), [.numPad, .sizes], fun s => padBits.get s + 6 ≤ dataBits.get s⟩,
  ⟨"interleaver-size", some (.iss, "2026-12-23"), [.bypass, .config, .sizes], fun s => noInterleaver.get s == 1 ||
    match block? (bandwidth.get s) (modulation.get s) with
    | some B => B.size = codedBits.get s
    | none => false⟩]

def ldpcDecode : List Rule := [
  -- the limits of the measured decodes: 1, 2, 5, 20 and 63
  ⟨"decode-limit", none, [.ldpcConfig], fun s => 1 ≤ maxIterations.get s ∧ maxIterations.get s ≤ 63⟩,
  ⟨"queue-output", some (.chip, "2026-08-23"), [.ctrl], fun s => queueOutput.get s = 1⟩,
  ⟨"decode-no-deinterleaver", some (.chip, "2026-08-23"), [.bypass], fun s => noInterleaver.get s = 1⟩,
  ⟨"decode-no-descrambler", some (.chip, "2026-08-23"), [.bypass], fun s => noScrambler.get s = 1⟩,
  ⟨"ldpc-decoder-on", some (.chip, "2026-08-23"), [.bypass], fun s => noLdpcDecoder.get s = 0⟩,
  -- the chip waits for ever on a convolutional decode with too small a count (below); an LDPC decode with one was not tried
  ⟨"decode-sizes", none, [.ldpcSizes, .sizes, .readCount, .ldpcConfig], fun s =>
    match codeOf s with
    | some C => shortBits.get s = 0 ∧ dataBits.get s = C.k ∧ codedBits.get s = C.n ∧ readBits.get s = C.n
    | none => false⟩]

/-- Without `queue_output` such a decode writes its result all the same, unlike an LDPC decode: 40 decodes on one board (2026-12-23). -/
def bccDecode : List Rule := [
  ⟨"decode-no-deinterleaver", some (.chip, "2026-11-22"), [.bypass], fun s => noInterleaver.get s = 1⟩,
  ⟨"decode-no-descrambler", none, [.bypass], fun s => noScrambler.get s = 1⟩,
  ⟨"viterbi-on", none, [.bypass], fun s => noViterbi.get s = 0⟩,
  -- the four patterns are right on a chip (600 decodes, 2026-12-23); nobody has tried another one in a decode
  ⟨"decode-puncture", none, [.bccConfig, .puncMask, .sizes], fun s =>
    (punctureLength.get s, puncture.get s) ∈ punctures ∧ 2 * dataBits.get s % punctureLength.get s = 0⟩,
  ⟨"decode-sizes", some (.chip, "2026-11-22"), [.sizes, .readCount, .numPad, .bccConfig, .puncMask], fun s =>
    padBits.get s < dataBits.get s ∧ readBits.get s = codedBits.get s ∧
      codedBits.get s = 2 * dataBits.get s / punctureLength.get s * (kept (puncture.get s) (punctureLength.get s)).length⟩]

/-- What `vspa-check` warns of, though `accepts` takes the command: the ISS drops the highest bit of the state, the chip does not (146 decodes with
such states on one board). -/
def cautions : List Rule := [
  ⟨"decode-state-iss-differs", some (.chip, "2026-12-20"), [.config, .bccConfig], fun s =>
    encode.get s = 1 ∨ ldpc.get s = 1 ∨ (startState.get s < 32 ∧ endState.get s < 32)⟩]

/-- The rules for a command. -/
def rules (s : Regs) : List Rule :=
  common ++
    if encode.get s = 1 then
      if ldpc.get s = 1 then ldpcCommon ++ encodeCommon ++ ldpcEncode else bccCommon ++ encodeCommon ++ bccEncode
    else if ldpc.get s = 1 then ldpcCommon ++ ldpcDecode else bccCommon ++ bccDecode

def violations (s : Regs) : List String := ((rules s).filter fun r => !r.ok s).map (·.name)

/-- **The check**: the command breaks no rule. -/
def accepts (s : Regs) : Bool := (rules s).all fun r => r.ok s

theorem accepts_rule {s : Regs} (h : accepts s = true) {r : Rule} (hr : r ∈ rules s) : r.ok s = true :=
  List.all_eq_true.1 h r hr

/-- **No accepted LDPC decode throws its result away**: `queue_output` is set. -/
theorem accepts_queueOutput {s : Regs} (h : accepts s = true) (he : encode.get s ≠ 1) (hl : ldpc.get s = 1) : queueOutput.get s = 1 := by
  have := accepts_rule h (r := ⟨"queue-output", some (.chip, "2026-08-23"), [.ctrl], fun s => queueOutput.get s = 1⟩)
    (by simp [rules, he, hl, ldpcDecode])
  simpa using this

/-- A rule looks at no register but the ones it names. So a tool that knows only some registers can still say which rules are broken. -/
theorem rules_reads (s : Regs) {r : Rule} (hr : r ∈ rules s) (t : Regs) (h : ∀ x ∈ r.reads, t x = s x) : r.ok t = r.ok s := by
  have key : r ∈ common ∨ r ∈ ldpcCommon ∨ r ∈ bccCommon ∨ r ∈ encodeCommon ∨ r ∈ ldpcEncode ∨ r ∈ bccEncode ∨ r ∈ ldpcDecode ∨
      r ∈ bccDecode := by
    simp only [rules] at hr
    (repeat' split at hr) <;> simp only [List.mem_append] at hr <;> grind
  simp only [common, ldpcCommon, bccCommon, encodeCommon, ldpcEncode, bccEncode, ldpcDecode, bccDecode, List.mem_cons,
    List.not_mem_nil, or_false] at key
  rcases key with (h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1) | (h1 | h1 | h1) | h1 | (h1 | h1 | h1 | h1) |
      (h1 | h1 | h1) | (h1 | h1 | h1 | h1 | h1 | h1) | (h1 | h1 | h1 | h1 | h1 | h1) | (h1 | h1 | h1 | h1 | h1) <;> subst h1 <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h <;>
    simp only [Field.get, codeOf, codedLen, readHalves, writeHalves, outLen, encode, ldpc, clearPending, swReset, modulation, bandwidth,
      streams, bccEncoders, stride, transposeEn, dataBits, codedBits, padBits, puncture, punctureLength, startState, endState, repeatEn,
      blockLength, rate, maxIterations, shortBits, repBits, noInterleaver, noViterbi, noBccEncoder, noScrambler, noLdpcEncoder, noLdpcDecoder,
      noDmemInterface, seed, mode11b, readBits, srcAddr, srcKeep, dstAddr, dstRepeat, startType, queueOutput, firstSymbol, beforeLast,
      lastSymbol, h] <;> try rfl

/-- An accepted encode announces as many coded bits as it makes. -/
theorem accepts_codedBits {s : Regs} (h : accepts s = true) (he : encode.get s = 1) : codedBits.get s = codedLen s := by
  have := accepts_rule h (r := ⟨"coded-bits", some (.iss, "2026-12-23"), [.sizes, .config, .ldpcConfig, .ldpcSizes, .bccConfig, .puncMask], fun s => codedBits.get s = codedLen s⟩)
    (by by_cases hl : ldpc.get s = 1 <;> simp [rules, he, hl, encodeCommon])
  simpa using this

/-! Known mistakes, refused: the LDPC decode that computes and writes nothing, the interleaver left on in a decode, the
`DMEM` interface switched off, and the pattern for rate 2/3 from the vendor driver's documentation. -/

/-- Registers from a list; the others are 0. -/
def ofList (l : List (Reg × Nat)) : Regs := fun r => (l.lookup r).getD 0

private def goodDecode : List (Reg × Nat) := [(.config, 0x1002), (.sizes, 648 * 2 ^ 16 + 324), (.ldpcConfig, 20 * 2 ^ 16),
  (.readCount, 648), (.src, 0x800), (.dst, 0x1800)]
example : accepts (ofList (goodDecode ++ [(.bypass, 0x09), (.ctrl, 0x54)])) = true := by decide
example : violations (ofList (goodDecode ++ [(.bypass, 0x09), (.ctrl, 0x50)])) = ["queue-output"] := by decide
example : violations (ofList (goodDecode ++ [(.bypass, 0x08), (.ctrl, 0x54)])) = ["decode-no-deinterleaver"] := by decide
example : violations (ofList (goodDecode ++ [(.bypass, 0x49), (.ctrl, 0x54)])) = ["dmem-interface"] := by decide
example : violations (ofList [(.config, 0x11001), (.sizes, 288 * 2 ^ 16 + 192), (.puncMask, 7), (.bccConfig, 3), (.bypass, 0x09),
  (.readCount, 192), (.dst, 0x1800), (.ctrl, 0x50)]) = ["coded-bits", "puncture-pattern"] := by decide

end Vspa.Fecu
