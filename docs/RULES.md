# vspa-check rules

`vspa-check [--json] [-v] [--trace] [--strict] [--error RULE] [-DNAME[=VAL]] [--au-count N] files…` checks VSPA2 `.sx`
assembly against the VLIW pipeline rules below. It prints one `file:line: severity[ID]: message`
line per finding (`Diag.render`), or a JSON array with `--json`. Infos are only shown with `-v`.
It exits with 1 if any finding is an error, and with 2 on a usage error.

Sources: `VspaModel/Sx/*` (cpp and parser), `VspaModel/Timing/*` (classification, traces, rules),
`VspaModel/Timing/Main.lean` (CLI). Tests: `tests/timing/` (corpus, `mutate.py`, and the rule tests `rules/*.sx` with `// expect RULE` markers, run by `python3 -I tests/timing/rules/check_rules.py`).

## Severity policy

- **error**: the rule comes from the ISA manual or was measured, and no known-good kernel breaks it.
  Every error in the corpus is either a real bug or a documented exception.
- **warning**: the rule is probably right, but correct kernels break it on purpose (prologs,
  intentional junk, deliberate idioms), or the model is not exact enough to call it an error.
- **info**: true but harmless, or the evidence contradicts itself. Shown only with `-v`.

A source line that contains `lint:ok` or `vspa-check: ok` suppresses warnings and infos for
that line. Errors are never suppressed.

## Strict mode

Generated code (for example by a compiler) runs with `--strict`: the rules in
`strictRules` (`Timing/Main.lean`) report errors instead of warnings. A compiler never reads the
old value of a register on purpose, so there such a finding is a miscompile. Hand-written kernels
do it on purpose (software pipelining), so the default stays a warning. `--error RULE`
(repeatable) does the same for one rule.

| Rule | Why strict | Evidence |
|---|---|---|
| T5-wr-prec, T16-nco-s1 | A compiler means the format or the operand its source order shows; hand code may use the difference on purpose (vspa-lib `matrix_bmult_asm.sx`: four `wr` after a `set.prec` single → half) | ISS `vprec.sx`, `quirk.sx` |
| T3-scalar-ld-data | The vector load's data is gone, so no code can mean it. Only a warning by default because the machine models it and the chip does the same | ISS probe 2026-12-22, one board 2026-12-23 |
| T17-vincr-twice | One of the two sets is dead, so generated code has it by mistake | ISS 2026-12-22 |
| T19-vra-unknown | Generated code must not depend on ranges left by a caller or a callee | corpus scan 2026-12-22: 89 of the 90 functions that set a range return with it active; the callee clears (80 of 90 start with `clr.VRA`) |
| T12-lds-use | A read 1–3 bundles after a scalar `ld` sees the old value | ISS (oracle WAW/read probes 2026-12-21/22); llvm: an empty inline asm counted as a bundle gave a real ISS miscompile in rlnc_i that the default mode only warned about |

Rule tests: `tests/timing/rules/vra_strict.sx`, `tests/timing/rules/lds_strict.sx` (`// vspa-check-args: --strict`, `expect
RULE:error`) and `lds_default.sx`.

## Evidence tiers

Names such as `oracle/...`, `tests/machine/...`, `tests/pack/...`, `tests/full/...`, MACHINE.md or BACKEND.md are the
measurement programs and notes behind a rule. They are part of a larger model and not in this
repository. "ISS" is NXP's instruction-set simulator ccssim2, "one board" an LA9310.

- **ISA**: the VSPA2 ISA manual, cited as `ISA 03x §…` (`vspa_isa/` in vspa-agent-skills).
- **ISS-measured**: test programs run on the ISS.
- **corpus**: inferred from known-good kernels that are bit-exact on the ISS or on silicon.
- **contradiction**: the sources disagree. The rule is kept as info and the conflict is named.

## Analysis model

1. **cpp** (`Sx/Preprocess.lean`). Handles `#define` (object-like and function-like),
   `#undef`, `#if/#ifdef/#ifndef/#elif/#else/#endif` with `defined`, line continuations and
   comments. Predefined: `__AU_COUNT__` (`--au-count`, default 16) and `__VSPA2__`.
   `#include` is **not followed**, so macros from headers are unknown. An unknown identifier in
   `#if` counts as 0, and in a `set.loop` count it means "count unknown".
2. **Parser** (`Sx/Parse.lean`). One source line is one VLIW bundle, `;` separates instructions,
   and labels are `X:`. Only `.text` / `.text.*` / `.vcpu` sections are analysed. IPPU code
   (`.itext`, `.ippu`) is a different ISA and is skipped. A file that uses GNU-as macros
   (`.macro`, `.rept`, `.irp`, `.if`) is not analysed at all (info `SX-asm-macro`).
3. **Traces** (`Timing/Trace.lean`). The checker builds linear executions per entry point
   (`.global` / `@function` labels):
   - Hardware loops are unrolled k = max(2, ⌈8/len⌉+1) times, or the literal count if it is
     smaller, so the wrap-around (last bundle → loop_begin) is checked.
   - A count that is not a constant (`set.loop gN, …`) can also be smaller than k, down to 1 (0 runs
     the body 65536 times, MACHINE.md). Every smaller count gets a short trace of its own
     (`shortTraces`), and loops near or inside each other every combination that one latency can span.
     The rules about unused results (T1-rd-dead, T2-op-no-wr, T3-ld-lost) do not count there: a loop starts
     work for its next iteration, and the last one's stays unused. Above 5000 such traces the rest is left out, with the info `I-trace-cap`.
   - A loop's extent comes from the size in `set.loop cnt, size` when one is given. The
     markers are cosmetic then (ISA 03g §4.17.7), and NXP even comments out `loop_end`.
     Otherwise it comes from `loop_begin` / `loop_end`. `set.loop cnt` inherits the previous size.
     A size is 1 to 1024, coded as size - 1 in ten bits, and the assembler refuses any other. The reader takes the markers
     for a size of 0 or one it cannot evaluate.
   - `jmp` / `rts` end a trace after their 2 delay slots. Conditional jumps fall through.
     For the taken edge of every `jmp` / `jmp.cc` to a label there is a short trace of its own
     (`takenTraces`): 16 bundles before the jump, the jump and its 2 delay slots, 16 bundles from
     the target on, between barriers. It sees a latency that spans one jump (`div` 7, `set.prec` →
     `wr` 7; the others are ≤ 4, so only a use in a delay slot or right behind it can be early); a
     second jump inside the window is not followed. Code that no trace reaches starts a new trace
     behind a **barrier** (unknown state). `jsr` also inserts a barrier. Rules never look across a barrier, so findings that need context across a branch
     are not reported: the checker prefers "not analysed" over a false error.
   - Traces are capped at 200 000 bundles (info `I-trace-cap`).
4. **Rules** (`Timing/Rules.lean`) run on traces (dynamic rules) or on the bundle list
   (static rules). Findings are de-duplicated by (line, rule).

## Rules

The "Checker" column says how the rule is checked. "Limits" lists what the check misses or
over-reports.

### T1 — rd snapshot (ISS-measured)

Statement: an AU or SAU op in bundle K uses, for each port S0/S1/S2, the newest `rd` of that
port in a bundle ≤ K−2.

| ID | Sev | Checker | Limits |
|---|---|---|---|
| T1-op-before-first-rd | warning | An op with no rd ≥ 2 bundles back in a trace that starts clean (an entry point). | Prologs feed junk on purpose. |
| T1-rd-reuse | warning | Two ops consume the same rd snapshot of a port, because no new rd sits exactly 2 bundles before the second op. | Deliberate in Horner chains (`maf`) and repeated `cmad` (mini_dft). The ports an op uses are approximated: every rd'd port counts. |
| T1-rd-dead | warning | An rd is overwritten by the next rd of the same port before any op consumes it, **and** that next rd is itself consumed. | Trailing over-reads after loops are not reported. |

### T2 — V register and wr (ISS-measured, refined by the corpus)

Statement: V holds the newest op result. A `wr` in bundle J writes the newest AU op in a
bundle ≤ J−4. In a dense schedule that is exactly K+4; some kernels write
at K+5 and later with idle bundles in between, so V persists. SAU results (`rcp`, `rrt`, `srt`,
`padd`) are written with `wr.fn` / `wr.fn1` 2 bundles after the op.

| ID | Sev | Checker | Limits |
|---|---|---|---|
| T2-wr-before-first-op | warning | A wr with no AU op ≥ 4 bundles back (clean trace). `clr.au` counts as an op here (a wr 4 bundles later writes +0, as in the machine model). | Prolog junk. |
| T2-wr-dup | warning | Two wr of the **same** mnemonic catch the same op; not reported when that op is `clr.au` (zeroing several registers, e.g. wifi `wds_au.sx`). | Writing one result twice can be deliberate (sigcond ddc8x:192). |
| T2-wr-partial | warning | A wr catches an op that the next bundle continues with `rmac` / `cmac` / `mafac`: it writes a partial sum. | The timing is an ISS measurement. The severity is a judgement (rarely a deliberate intermediate): no public kernel here has the pattern. |
| T2-sau-wr | warning | `wr.fn` not exactly 2 bundles after an SAU op, or with no SAU op before it. `nco` counts as an SAU op; its result stays until the next one (🧪 ISS, `oracle/probe_nco.py`: `wr.fn` at +2, +3, +4 all see it), so a `wr.fn` ≥ 2 bundles after an `nco` with no newer SAU op is not flagged. | For `rcp`/`rrt`/`srt`/`padd` the latency comes only from the ISA text, and whether their result persists is unverified. |
| T2-op-no-wr | info | The op's result is replaced before any wr catches it. | Normal inside accumulation chains. |

A common reading is "the wr is at K+4"; the corpus shows that any J ≥ K+4 works while
no newer op intervenes. The checker follows the corpus.

### T3 — loads (ISS-measured; ISA 03c §4.8)

Statement: a vector `ld [..]` delivers its line to the load buffer 3 bundles later.
`ld.<Rmode> Rn` (normal, h2l, l2h, …) commits the newest landed line into Rn. The same landing
may be committed several times (h2l/l2h splits), and dummy loads used as pointer bumps are legal.
Scalar loads use the same pipeline and commit themselves.

| ID | Sev | Checker | Limits |
|---|---|---|---|
| T3-ld-lost | error | A vector landing is never committed while a neighbouring landing is committed ≥ 2 times: a commit is one bundle off. | Needs the neighbour pattern; a lone missed commit looks like a pointer bump. |
| T3-commit-stale | error | A commit re-reads an old landing (> 3 bundles ago) into a register that already received it, while a vector ld is 1–2 bundles in flight: the commit is too early. | Only registers in the same trace segment. |
| T3-commit-before-first-ld | warning | A commit with no landing before it (clean trace). | Prolog junk. |
| T3-scalar-ld-data | warning (error with `--strict`) | A scalar `ld` / `ldh` brings its whole memory line, and its own offset, into the load data register, 3 bundles later like a vector ld: a commit after that gets this line, not the one of the vector ld before it. Evidence: 🧪 ISS 2026-12-22, scratch probe (`ld`, `ldh` 1..7 bundles before `ld.normal` / `ld.h2l`: old line at 1, 2, new from 3 on); ✅ the same on one board, 2026-12-23 (`dreg.sx`). | A commit whose newest landing is a scalar load, with a vector landing before it. | The machine does the same (docs/MACHINE.md, `dreg.sx`). Generated code and board trees: 0 hits. |

### T4 — fnop (ISS-measured)

Statement: `fnop` nulls the data-path instructions of its bundle, but not `rts`. The ISS takes
`rts; fnop` and `fnop; rts` in both orders. The assembler rejects `jmp L; fnop` ("Invalid opC
instruction at the position of 2") and `mv g0, 3; fnop` ("Invalid opS").

| ID | Sev | Checker | Limits |
|---|---|---|---|
| T4-fnop-bundle | error | fnop together with any other instruction (`loop_begin` / `loop_end` markers do not count): the companions are lost, or the bundle does not assemble (jmp/jsr, scalar ALU). `fnop; rts` alone is legal and reports nothing. | Which data-path companions the assembler accepts is only known per example. |

### T5 — mode lead time (ISS-measured 2026-12-20, oracle/probe_timing.py)

The ISS measurements cover lead times d = 0..4 bundles between the set and the rd, `set.Smode`
and `set.prec` alike, with or without a previous op's rd 0–2 bundles before the set:
- **No stall.** Cycles equal bundles, so an earlier report of a ≈ 90-cycle stall does not reproduce. Its
  trigger is unknown, and the old T5-mode-lead rule is gone.
- `set.Smode` applies to an rd in its own bundle, even when that rd belongs to the earlier op.
- `set.prec` does **not** apply in its own bundle: an rd there reads with the old precision. The
  new precision applies from d = 1.
- A `wr` uses the Vprec of the newest `set.prec` ≥ 7 bundles before the wr, wherever the rd was
  (🧪 ISS 2026-12-22: wr 6, 7, 8, 9, 12, 16 bundles after the rd, `set.prec` at every place from 2
  before the rd to the wr, single ↔ half_fixed). With the wr 6 bundles after the rd that is the Vprec
  from before the rd, which is why it looked latched there; a later wr takes a `set.prec` in between
  (T5-wr-prec).

The machine semantics (docs/MACHINE.md) models these rules.

| ID | Sev | Checker | Limits |
|---|---|---|---|
| T5-prec-same-bundle | info | `set.prec` beside an rd: that rd reads with the old precision. | Info only. NXP code does this deliberately (52 hits in the corpus): the rd belongs to the previous op. |
| T5-wr-prec | warning (error with `--strict`) | A `wr` more than 6 bundles after its op's rd, with a `set.prec` between the rd and 7 bundles before the wr that changes Vprec: the wr writes in the new format. | On the unrolled traces; only with a known Vprec before the rd. |

### T6–T8 — pointers (ISS-measured; ISA 03d)

Statement: `set.VRAptr` takes effect from the next bundle. rS0–2 and rV are in halfwords (64 per
register at 16 AU); rSt counts registers. `set.VRAincr` and the post-increment of rd / wr / st are
tracked, and unknown values make the pointer unknown.

| ID | Sev | Checker | Limits |
|---|---|---|---|
| T6-vraptr-same-bundle | info | An rd / wr in the bundle that sets its pointer uses the old pointer. | Very common and usually intended. |
| T7-wr-st | warning | A st of register Rn (rSt) in the same bundle as a wr into Rn (rV): the st stores the old contents. | Deliberate in matrix_bmult, sigcond, fftDIT128, zf_equalizer (store the previous result). |
| T8-ld-rd-same-bundle | info | An rd of Rn in the same bundle as a commit into Rn sees the old value. | Other notes say the opposite; info only. Unaligned pointers over-approximate to 2 registers. Sliding windows do this on purpose (186 hits in the corpus). |

### T9 — hardware loops (ISA 03g §4.17)

| ID | Sev | Checker | Limits |
|---|---|---|---|
| T9-loop-markers | error / warning | The label form `set.loop c, LS, LE` without matching markers (error), or a label that is not found (warning). | |
| T9-loop-size | error / warning | The size runs past the end of the code (error), or the size and the markers disagree (warning: the size wins, the marker is ignored). | |
| T9-loop-no-end-marker | info | A sized loop without `loop_end` (legal). | |
| T9-loop-unmatched | error | A `loop_begin` with neither a size nor a `loop_end` (error); a stray `loop_end` (warning). | |
| T9-loop-same-end | error | Two `loop_end` in one bundle. | |
| T9-loop-no-setloop | error | A `loop_begin` without a `set.loop` since the previous `loop_begin` (§4.17.5 #3). | Static order, not per path. |
| T9-loop-setloop-gap | error | `set.loop` and `loop_begin` in one bundle, or in adjacent bundles (§4.17.5 #2). | |
| T9-loop-jump-tail | error | `jmp` / `jsr` in the last 3 bundles of a loop (§4.17.5 #6). | |
| T9-loop-stop-tail | error | `loop_stop` in the last 3 bundles of a loop (§4.17.5 #11). | |
| T9-loop-short-inner-tail | error / warning | A 1–2-bundle loop that ends in the last 3 bundles of its outer loop (§4.17.5 #7, "non-deterministic"). Error when it ends 1 bundle before the outer end (the manual's example); warning at a distance of 2, which NXP's own decimator / dft kernels use. | The ISS runs the error cases correctly (see the triage). |
| T9-setloop-unused | warning | A `set.loop` that no `loop_begin` uses before the next `set.loop` / end of routine. | Dead set.loops exist in the NXP FFTs. |

### T10 — jumps (ISA 03g §4.18)

Statement: a jump has 2 delay slots that always execute.

| ID | Sev | Checker | Limits |
|---|---|---|---|
| T10-jump-delay-slot | error | `loop_begin` or `rts` in a delay slot. | |
| T10-jump-back-to-back | error | A jump in a delay slot, unless both jumps are conditional (§4.18.3). | |

### T11–T13 — scalar side

| ID | Sev | Statement / evidence | Checker | Limits |
|---|---|---|---|---|
| T11-cc-setup | warning | Condition codes need 1 intervening bundle (ISA 03g Table 74). | A conditional instruction right after a compare, with no other compare 2–4 bundles back. Interleaved cmp pairs that read the older flags are a deliberate idiom (wifi, marked `lint:ok`). | Does not track which flags a compare sets. |
| T12-lds-use | warning (error with `--strict`) | A scalar load's value is usable 4 bundles after the ld (ISS; ISA 03c). | A read of a loaded register 1–3 bundles after the scalar load (`ld`, `ldh`, and every register of `ldm` and `popm`). The target of an op that works on its old value is read too (`sub g3, 1`, see below). | Register aliases (g / a) are matched by name. |
| T13-done-pending | error | `done` must wait 3 bundles after a load and 1 after a store (ISA 03c §4.8.3). | Backwards scan from `done`. | |
| T17-mpy-div-use | error | An `mpy` result is seen from the 4th bundle on, a `div`/`mod` result from the 7th, a `log2` result from the 2nd: a reader 1–3 (`mpy`), 1–6 (`div`/`mod`) or 1 (`log2`) bundles later reads the old value. Evidence: 🧪 ISS 2026-12-21, oracle read probe (`mv gX, gD` at d = 1–7: `mpy` old at d ≤ 3, new from 4; `div` old at d ≤ 6, new at 7; `ld` likewise old at d ≤ 3); BACKEND.md §5.3. | A read of the destination register on the unrolled traces; the walk stops at the next write of that register, a barrier or an unknown successor. Two-operand forms (`mpy g0, 6`) write their first operand and read it (see below). | Loads are left to T12-lds-use (a warning). Corpus (155 files): 2 hits, see the triage. |
| T17-jump-reg | error | `jsr gX` / `jmp gX` read gX one bundle earlier than other readers: a plain write (`mv`, ALU) must be ≥ 2 bundles before, a `ld`/`mpy` ≥ 5, a `div`/`mod` ≥ 8. Evidence: 🧪 ISS 2026-12-21, oracle probe (`ld g3` → `jsr`/`jmp g3` at d = 1–7: old up to 4, new from 5; `mv g3, g4` → old at 1, new from 2; `mpy` → old up to 4; `div g3` → old up to 7, new from 8; `add g3` → old at 1, new from 2). A write to gX in the jump's delay slot 1 or 2 does not change the target (🧪 ISS, same probe: old in both; a write in the jump's own bundle does not assemble, both are opC). `jsr`/`jmp` through an `a` register and `ld aX` do not assemble. Rule tests: `tests/timing/rules/jump_reg.sx` (`check_rules.py`). | On the unrolled traces: a jump through the destination of a late op 1 … L bundles later, or through the destination of a plain write in the next bundle. | Corpus (155 files, 11 register jumps): 0 hits. |
| T17-mvip-slow | error | A `mvip gX, #i` read of an IP word in the slow range 0x40..0xFF (byte offsets 0x100..0x3FF) reaches gX one bundle later than other reads: a reader in the next bundle sees the old gX. Evidence: ✅ silicon (a FECU status read) and 🧪 ISS 2026-12-21 (scratch probe: 0x40, 0x41, 0x80 old at +1, new at +2; 0x1a, 0x3f, 0x100 new at +1). | A read of gX 1 bundle after such a `mvip` with an immediate index, on the unrolled traces (`Classify`: a late result with L = 2). `mvip gX, [gZ]` is not checked (index unknown); jumps through gX and write-after-write are not measured and not reported. Rule test: `tests/timing/rules/mvip_slow.sx`. | |
| T17-vra-read-use | error | `mv.w gX, [rS0]` / `mv.h gX, [rS0]` reach gX from the 2nd bundle on: a reader in the next bundle sees the old gX. The element is read late: a `ld.<Rmode>` commit or a `wr` into the line in the `mv.w`'s own bundle is already seen; a `set.VRAptr rS0` acts from the next bundle. Evidence: 🧪 ISS 2026-12-22, scratch probe (`mv g0, gX` at d = 1 old, 2 new; commit / `wr` at d = −1 old, 0 … 3 new; `set.VRAptr rS0` at d = 1 … 3 new). | A read of gX 1 bundle after the `mv.w`/`mv.h` on the unrolled traces (`Classify`: a late result with L = 2). Jumps through gX and write-after-write are not measured and not reported. Rule test: `tests/timing/rules/vra_read.sx`. | `mv.h` only at d = 1/2. |
| T17-xtrm-use | error | An `xtrm` result (gX, aU or both) is seen only from bundle L on. N half-words, M elements searched (N under half S2prec, N/2 under single; halved again in `even` mode), B = 32 (half) or 16 (single): L = log2 min(M, B) + max(2 + ⌈M/B⌉, 1 + ⌈N/32⌉). In `all` mode that is the ISA formula (03d §4.11.1.5); in `even` mode the engine still steps through all N half-words, so from N = 128 on the result comes 1, 3, 7 bundles later than the ISA formula says (N = 128, 256, 512). The engine reads one group of 32 half-words per bundle through rS2, starting in the `xtrm`'s bundle; a commit or `wr` into a line is seen if it is in or before the bundle that reads that group. Evidence: 🧪 ISS 2026-12-22, scratch probe (N = 4 … 512; half all / even, single all; the ISS rejects `even` under single S2prec with a warning; group timing at N = 128 single: a commit into the 3rd/4th group's line 3 bundles after the `xtrm` is seen, 4 is not). | A read of a result register 1 … L−1 bundles after the `xtrm` on the unrolled traces; N, mode and S2prec from the newest `set.xtrm` and `set.prec` before it on the trace (both needed, else not checked). Rule test: `tests/timing/rules/xtrm.sx`. | VRA writes into lines the engine has not read yet are not checked. |
| T17-vptr-cancel | error | ISS and silicon differ (✅ one board, 2026-12-22: on the chip rV steps). On the ISS: `fill.w` / `mv.w [rV]` in the same bundle as a `set.VRAptr` of another port (rS0, rS1, rS2, rSt): rV keeps its pointer, the post-increment is lost, and the next write through rV hits the same word or line. `wr`, `rd` and `st` beside a `set.VRAptr`, and `set.VRAincr` beside `mv.w`, lose nothing; a `set.VRAptr rV` in the bundle wins anyway. Evidence: 🧪 ISS 2026-12-22 (tests/machine/vspa/vptr.sx, each case on its own words; `Machine.vCancel`). Found when the packer joined `set.VRAptr rSt` with the last `mv.w [rV]` of a line. | Per bundle: a write through rV (`fill.*`, `mv.*` with `[rV]` first) and a `set.VRAptr` of another port, without a `set.VRAptr rV`, unless rV's increment is known to be 0 on the trace (`set.VRAincr rV, 0` or `clr.VRA`) or a `set.VRAptr rV` comes before the next write through rV (`fill`, `mv.* [rV]`, `wr`; the end of the trace counts as a use). Rule test: `tests/timing/rules/vptr.sx`. | — |
| T17-vptr-twice | error | Two `set.VRAptr` (also `setA`, `setB`) of one port in a bundle trap, with equal values too; the assembler takes them. `mv.VRAptr` beside a `set.VRAptr` runs. | 🧪 ISS 2026-12-22 (`ptr2.sx`); silicon not checked. No file of the corpus has such a bundle. | — |
| T17-vincr-twice | warning (error with `--strict`) | Of two `set.VRAincr` of one port in a bundle the one in slot B wins. The assembler puts the first of two plain `set.VRAincr` into slot B, so the first one in the text wins. | 🧪 ISS 2026-12-22 (11 pairs, plain, `setA`, `setB`); silicon not checked. | Not reported when both values are known and equal. |
| T17-vincr-same | error | `fill.w` / `mv.w [rV]` beside `set.VRAincr rV`, in either text order: ISS and silicon differ. The ISS steps rV by the new increment (🧪 2026-12-22, `tests/machine/vspa/vincr.sx`), the chip by the old one (✅ one board, 2026-12-22). `wr`, `rd` and `st` use the old increment on both. | Bundles with both, where rV is used again before a `set.VRAptr rV`. | Not reported: an unchanged increment. fsvspacc uses the pairing. |
| T17-mv-lost | error | ISS and silicon differ (✅ one board, 2026-12-22: the chip does not do this). On the ISS: `mv X, S` beside `set.VRAptr` / `set.VRAincr` (any port, `setA` too) with a value 256..383, S one of g6, g7, a10, a11: the `mv` is lost, X keeps its value (not lost: value 384, increments -64 and -192, X = `nco_phase`). vspa2-as takes the bundle. Evidence: 🧪 ISS 2026-12-22 (`tests/pack/rand_pack.py`, control 6). | Every bundle; a value that is not a constant is not checked. | 0 corpus hits. |
| T17-sth-au | error | ISS and silicon differ (✅ one board, 2026-12-22: the chip does not do this). On the ISS: `sth` beside `rmad`, `rmac`, `mads` or `maf`: the AU op gives a wrong result (mostly 0); `cmad`, `cmac`, `clr.au` and the other stores are fine. Evidence: as above, control 7. | Every bundle. | 0 corpus hits. |
| T17-ldhs-mads | error | `ldh.s` beside `mads`: on the ISS the `mads` computes `rmad`, so it is wrong where S0·S1 is negative; `ldh`, `ld` and the other AU ops are fine (🧪 ISS 2026-12-23, `tests/full/diff_mix.py --pairs`). Silicon not measured; `sth` beside an AU op, which looks alike, is fine there. | Every bundle. | 0 corpus hits. |
| T17-ld-rvstep | error | ISS and silicon differ (✅ one board, 2026-12-22: the chip does not do this). On the ISS: `fill` / `mv.w` / `mv.h [rV]` beside `ld.<Rmode> Rn` or `clr Rn` exactly 3 bundles after a scalar load `ld` / `ldh gX, [aN]…`: rV keeps its pointer, the post-increment is lost (not at 4..8 bundles). Evidence: as above, control 8. | Not reported when rV is set again before its next use. | 0 corpus hits. |
| T18-late-waw | error | A late result (loads and `mpy`: 4 bundles, `div`/`mod`: 7) lands after a younger write to the same register 1–2 (`ld`/`ldh`/`mpy`) or 1–5 (`div`/`mod`) bundles later and overwrites it. From 3 (6) bundles on, the younger write wins. Evidence: 🧪 ISS 2026-12-21, oracle WAW probe (`ld`, `ldh`, `mpy`, `div`, `mod`; `mv g3, 222` at d = 1–8; final value read back). | A write of the destination register 1 … L−2 bundles after the late op, on the unrolled traces; a younger late write counts with its own latency (a `ld` after a `ld` lands after it, 🧪 ISS 2026-12-22; `ld` or `mpy` 1–2 bundles after a `div` is overwritten). | `ldm` and vector loads are not tracked. Corpus (155 files): 0 hits. |

### T19 — VRA address ranges

| ID | Sev | Statement / evidence | Checker | Limits |
|---|---|---|---|---|
| T19-vra-unknown | warning (error with `--strict`) | A port's ranges (`set.VRArange1/2`) are unknown at function entry and after a `jsr`: callers leave them active. Corpus scan 2026-12-22 (159 preprocessed files, 511 functions): 89 of the 90 functions that set a range return (or call) with it active, 80 of the 90 start with `clr.VRA`, and no caller relies on a range across a call. A stale range moves the pointer only when it reaches the stale wrap address. | Forward over the trace: a step through a port (`rd Sx`; `wr`, `fill`, `mv.* [rV]` for rV; vector stores for rSt) before `clr.VRA` or both `set.VRArange1` and `set.VRArange2` of that port, counted from a clean entry or a `jsr` barrier. One report per port and segment. | Code reached only by a jump (a leading barrier) is not checked. Hand-written corpus: several functions (stale ranges after an FFT call). |
| T19-vra-range2 | error | A step through a port with range 2 set while range 1 is `0, 0` traps the ISS (rc=1) at the first such access, also before the pointer reaches wrap 2; setting it without an access does not (🧪 ISS 2026-12-22, `tests/machine/vspa/vrange2.sx`). The machine stops there too. | The same forward pass, where both ranges are known. | Silicon not checked. |
| F1-fecu-command | error; warning if only rules without evidence of harm are broken; info for a part of a block; warning for a decode that is right on the ISS and unseen on a chip, or where the ISS and the chip differ | A write to the FECU's `CTRL` with register contents that the FECU model does not accept, by the rules of `Fecu/Config.lean` (docs/FECU.md; each has its evidence there: ISS 2026-12-23, or one board). | Constants from `mv gX, #` and `mvip` on the unrolled traces (`Timing/Fecu.lean`). Test: `rules/fecu_command.sx`. | Needs `CONFIG` as a constant. A register with an unknown content leaves the rules open that look at it. Constants from memory (a C struct) are not known. |

### T14 — NCO

| ID | Sev | Statement / evidence | Checker | Limits |
|---|---|---|---|---|
| T14-nco-phase-early | warning | A phase write (`mv nco_phase, gX`) reaches the NCO 2 bundles later. An `nco` in the write's own bundle or in the next one still continues the old accumulator. The first `nco` 2 or more bundles after the write starts at the new phase, and the advances of the earlier ones are dropped. Evidence: 🧪 ISS, `oracle/probe_nco.py` (cases `phase_d0`, `phase_d1*`, `phase_d2`; phases 8, 20, 40; 0 mismatches). | An `nco`, or a `rd S1` under S1nco, 0 or 1 bundles after a phase write, on the unrolled traces. The S1 mode is that of the newest `set.Smode` naming an S1 mode before the read on the trace; none found counts as not S1nco. Evidence for `rd S1`: 🧪 ISS, `oracle/probe_nco.py` check 3, cases `s1ph_*` (all modes, d = 0–3). Rule tests: `tests/timing/rules/nco_phase.sx`. | The `set.Smode` latency is not modelled: a read right after a `set.Smode` that switches S1 is judged by the new mode. Corpus: 0 hits (32 phase writes in 157 files; the sigcond kernels read S1 at 0–1 bundles after a phase write, under `S1i2i1r2r1`, not S1nco). |
| T14-nco-swap | warning | `mv nco_phase, gX` is an exchange: from the next bundle on gX holds the old phase look-ahead (the accumulator plus v), not the phase just written. Code that reads gX afterwards as if it still held the phase computes from the wrong value: a compiled loop `mv nco_phase, g0; add g1, g0, 16; add g0, g0, 32` ran the phases 48i, 48i + 32 instead of 32i, 32i + 16 (the machine predicts exactly that). Evidence: 🧪 ISS, `oracle/probe_nco.py` (cases `swap_val`, `swap_lat1`, checked on one board ✅ in check 3), and a scratch probe 2026-12-21 (reads 1–4 bundles after the write, and four variants of the loop, all equal to the machine). | A read of gX after `mv nco_phase, gX` on the unrolled traces, before gX is written again (64-bundle window). A read in the write's own bundle sees the old value and is not reported. Rule test: `tests/timing/rules/nco_swap.sx`. | Corpus: 0 hits (34 phase writes; the NXP kernels read the source only in the write's bundle, or copy first). Compilers: give `mv nco_phase` a copy of the phase, or treat gX as clobbered. |
| T16-wrfn-prec-early | warning | A `wr.fn` 0–6 bundles after a `set.prec` that changes Vprec (from the previous `set.prec` of the segment, or `single` at a clean start) still writes in the old format: `wr.fn` converts with the Vprec of a `set.prec` ≥ 7 bundles earlier. Evidence: 🧪 ISS 2026-12-21, oracle set.prec probes (MACHINE.md §NCO, Vprec). | On the unrolled traces; a `set.prec` with no known predecessor is not flagged. | 0 corpus hits (155 files); the corpus `wr.fn … set.prec single…` bundles keep Vprec. |
| T16-nco-s1 | warning (error with `--strict`) | ISS and silicon differ (✅ one board, 2026-12-23: S1 stays as it was 2 to 12 bundles after the `nco`). On the ISS: from 2 bundles after an `nco` its samples are the S1 operand of every AU op, until the next `rd S1` lands: an AU op without `.sau` there does not use the last `rd S1`. Evidence: 🧪 ISS 2026-12-22 (`nco; nop; rmad` gives the result of `rmad.sau`; `rcp` does not do this). | AU op ≥ 2 bundles after an `nco` with no `rd S1` ≥ 2 bundles before the op in between. | see the corpus table |
| T15-nco-kimm-f | warning | An `nco` ≥ 3 bundles after `mv nco_k, n` / `add nco_k, n` that followed an `mv nco_freq` (since the last `set.nco`), with no f write in between. ISS and silicon differ here: the ISS runs with the f of the last `set.nco`, silicon with the written f (✅ one board, 2026-12-21, `oracle/probe_nco.py` check 8); the model follows silicon. | On the unrolled traces; state reset at barriers. | 0 corpus hits (155 files): hand code re-writes `nco_freq` after the `nco_k` form. A warning because an ISS run of such code does not show what the board does. |
| T14-nco-setup-early | info | `set.nco`, `mv nco_k, gX \| n`, `add nco_k, n` and `mv nco_freq, gX` reach the generator 3 bundles later; an `nco` 0–2 bundles after one still runs with the old mode, k and f (and, for `set.nco` and the `nco_k` forms, the old accumulator). Evidence: 🧪 ISS, `oracle/probe_nco.py` check 3 (cases `setnco_d*`, `k_d*`, `kimm_d*`, `freq_d*`, `d` = 0–4; `set.nco` cannot share a bundle with `nco`, vspa2-as rejects it; 0 mismatches against `Machine.Nco`). | An `nco` 0, 1 or 2 bundles after a set-up op, on the unrolled traces. | As T14-nco-phase-early: `rd S1` under `S1nco` is not checked. Info, not warning: the NXP FFTs (vspa-lib `diffft`/`ditfft`, wifi `wds_au`, HDZ-B) write `mv nco_k` in or next to the bundle of an `nco` on purpose, so that the 2 `nco`s after it still use the old k (the twiddle step of the next stage). Corpus (155 files): 809 hits (296 at 0, 296 at 1, 217 at 2 bundles), all after `mv nco_k`, all this idiom. |

### Parser diagnostics

| ID | Sev | Meaning |
|---|---|---|
| SX-io | error | The file cannot be read. |
| SX-syntax | warning | An unparsable bundle; it is kept as an opaque bundle. |
| SX-cpp-if / SX-cpp-define | warning | A malformed cpp conditional or define. |
| SX-cpp-include | info | `#include` is not followed. |
| SX-cpp-error | warning | `#error` in the active configuration (pass the right `-D`). |
| SX-asm-macro | info | GNU-as macros: the file is not analysed. |
| I-trace-cap | info | A trace hit the 200 000-bundle cap. |

## Which ops read the register they write

`VspaModel/Timing/Targets.lean` has one row for each scalar op and number of operands: does the op use the old value of its target,
and from which bundle on is its result seen. `noRow` there proves that no form of the assembler with a `g` or `a` target is left out.
The rows are measured, not taken from a manual: 214 forms ran on the ISS behind a load of their own target, and the results were
compared with the rows (🧪 ISS 2026-12-23, 0 differences; silicon not measured).

- **Read**: the two-operand forms of `add`, `sub`, `rsub`, `and`, `or`, `xor`, `mpy`, `div`, `mod`, and `lfsr g, g`. They take the old value in
  their own bundle, like any source: `ld g3, …` and three bundles later `sub g3, 1` works on the g3 from before the load. This
  holds under a condition as well (`add.eq g3, 1`).
- **Not read**: all forms with three operands, moves, loads. `ldh` replaces the whole register, and `mvip g, #i, mask` keeps no bit of the old value.
- **A condition alone is no read.** An op whose condition is false (`mv.eq g3, 1`, `add.eq g3, g4, g5`) writes nothing. A load that is on its way
  into the target lands as if the op were not there, so nothing stale stays in the register. When the condition is true, the
  load overwrites the op's result 1 or 2 bundles after it, which T18-late-waw reports.

## Findings in the kernels of `tests/timing/corpus`

The 121 kernels give 2 errors and 91 warnings (2026-12-23). The two errors:

- **vspa-lib/cycShiftFD.sx:53** (`div g5,g5,g1` then `mod g7,g5,g1` in the next bundle): the `mod`
  reads the old g5, the dividend r0·2^16, which is what it wants: r1 = mod(r0·2^16, N_ZC) next to
  c1 = div(r0·2^16, N_ZC). A deliberate use of the `div` latency, not a bug.
- **wifi/wds_rx.sx:318** (`mpy g0, 6` at 312, `sub g4, g4, g0` 3 bundles later): without
  `WDS_TAPS` the `sub` reads the old g0. A real bug in that kernel, confirmed on the ISS.

Three warnings (T12-lds-use), all real bugs, confirmed on the ISS. The first two are reported since the target of a
two-operand op counts as read:

- **wifi/wds_rx.sx:319** (`ld g3, S(S_CV + 2)` at 313, `sub g3, 1` 3 bundles later): the `sub` works on the old g3. Again only
  without `WDS_TAPS`.
- **wifi/wifi_sta_pump.sx:906** (`ld g0, P(P_STALLS)` in the delay slot of the jump to `pl_stall`, `add g0, 1` 3 bundles later): the counter
  gets the old g0 plus 1.
- **wifi/wds_rx.sx:1177** (`ld g4, [g2]+2` in the delay slot of `jmp.ne cal` at 1183, `sl g4, g4, 1` 3 bundles later): each pass of the
  loop works on the value from before the load.

The other warnings are intended as far as they were looked at: prolog junk ("before-first"), Horner / repeated-cmad snapshot
reuse, T7 old-content stores, double wr, wifi compare idioms, dead set.loops, and T1-rd-dead at a loop exit.

## Mutation test (`python3 -I tests/timing/mutate.py`)

The test applies seeded mutations (default seed 1, 3 per kind and file) to the corpus and
counts findings that are **new** compared with the unmutated file. Move mutations that change
no consumer under the timing model (equivalent mutants) are skipped and counted separately.
Set `MUTATE_SHOW_MISSES=1` to list the undetected mutants.

| Mutation | Mutants | Error | Error + warning | Any |
|---|---:|---:|---:|---:|
| wr moved ±1 bundle | 296 | 2.0% | 78.0% | 95.9% |
| rd group moved ±1 | 290 | 2.1% | 98.6% | 98.6% |
| ld.<Rmode> moved ±1 | 276 | 62.3% | 81.2% | 82.6% |
| nop in a ld → commit shadow dropped | 11 | 54.5% | 63.6% | 63.6% |
| fnop added to a non-empty bundle | 345 | 100% | 100% | 100% |
| set.Smode / set.prec moved next to its rd | 284 | 1.1% | 1.1% | 3.2% |
| bundles between set.loop and loop_begin removed | 141 | 100% | 100% | 100% |
| loop_begin dropped | 223 | 19.3% | 100% | 100% |
| **Total** | 1866 | 38.7% | 78.2% | 81.6% |

Measured on the 121 public kernels (2026-12-23). The first run (2026-12-20), on a larger set, had 2181 mutants
and found 82.6 %.

Round 2 (2026-12-20, seed 1) changed one row. Moving a mode set to 1 bundle before its rd
is legal on the ISS: there is no stall, and the new mode applies from d = 1. So most of these
mutants are equivalent, and the old T5 info that flagged them all (100 % "any") is gone.

The wr / rd moves are mostly warnings because the same patterns occur on purpose in prologs.
Undetected nop drops are mostly in places where the shifted commit catches another landing
that is also valid by construction.

## Known limits

- Branch targets are not followed (barriers). A hazard across a taken jump or across a `jsr` is
  invisible.
- The trip count of a loop is assumed ≥ the unroll count. Loops that run once are over-checked
  at the wrap-around.
- `#include` is not followed, and GNU-as macro files are skipped.
- Pointer tracking stops at the first unknown value. An unaligned pointer covers 2 registers.
- Single precision versus half precision does not change the latencies here. The AU latency is
  modelled as a fixed number of bundles; the ISS shows no mode-switch stall (T5).
- IPPU code is skipped entirely.
