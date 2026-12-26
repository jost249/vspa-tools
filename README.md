# vspa-tools: an assembler, a timing checker and a fast simulator for the NXP VSPA2

Tools for the VSPA2 vector DSP of the NXP LA9310 (16 AU). The first two are
written in [Lean 4](https://lean-lang.org), the others in Python and C:

- **`vspa-as`** assembles `.sx` files into object files. On all 126 kernels and test sources here its objects are
  byte-identical to those of NXP's `vspa2-as`.
- **`vspa-check`** finds pipeline hazards in hand-written `.sx` kernels that the assembler accepts
  without a message: a `wr` in the wrong bundle, an operation that reads an old `rd`, a lost load, a wrong loop size.
- **`fastsim`** translates a linked program to C and runs it, at tens of millions of cycles per second on a PC. It was compared with NXP's simulator, not with a chip,
  and it refuses what it has no compared rule for. Needs Linux on x86-64 with AVX2, gcc and Python 3.10. [fastsim/README.md](fastsim/README.md)
- **`scripts/vspa_link.py`** links objects of `vspa-as` to such a program. It is small and refuses what it doesn't know.

Experimental. This is not an NXP product and not supported by NXP.

## Build

Needs only Lean ([elan](https://github.com/leanprover/elan) picks the version in `lean-toolchain`), no NXP software:

```sh
lake build        # .lake/build/bin/vspa-as and vspa-check
```

## Use

`vspa-as` handles macros itself but does not follow `#include`; run `cpp` first if a file has one.

```sh
cpp -P -D__VSPA2__ -D__AU_COUNT__=16 kernel.sx > kernel.sl
lake exe vspa-as -o kernel.o kernel.sl

lake exe vspa-check kernel.sx              # errors and warnings, exit code 1 on an error
lake exe vspa-check -v kernel.sx           # also infos
lake exe vspa-check --strict kernel.sx     # for generated code
lake exe vspa-check --json a.sx b.sx
lake exe vspa-check -DNLINES=32 kernel.sx
```

`vspa-check` doesn't report a mnemonic that it doesn't know; `vspa-as` refuses it. So run both.

An intended warning is silenced with `// lint:ok <reason>` on its line. Errors cannot be silenced.
The checker follows straight-line code, hardware loops and short windows across jumps to labels. It
does not follow calls or `#include`. It counts the target of two-operand instructions (`sub g3, 1`) as read; the first
release did not and missed a load still in flight there. No finding is no proof that a kernel is right.

| Document | Content |
|---|---|
| [docs/ENCODING.md](docs/ENCODING.md) | the instruction encoding, the object format, how the tables were learned |
| [docs/RULES.md](docs/RULES.md) | every rule of `vspa-check`, its evidence and its limits |
| [docs/FASTSIM.md](docs/FASTSIM.md) | how the simulator works, what was compared and what it refuses |
| [docs/FECU.md](docs/FECU.md) | the rules for FECU commands |

## Limits

- `vspa-as` knows the instruction shapes of its learning sources (464 VCPU and 24 IPPU forms), not the
  whole instruction set. It reports an error for others. ENCODING.md says how to add one.
- `vspa_link.py` has no libraries, no linker scripts and no IPPU code; NXP's linker does.
- `fastsim` has no DMA, no mailbox registers, no FECU and no NCO; its README has the whole list.
- Only the 16-AU single-precision VSPA2 of the LA9310.

## Tests

Without NXP software:

```sh
python3 -I tests/timing/rules/check_rules.py     # rule tests
python3 -I tests/timing/mutate.py                # seeded scheduling mistakes
make -C fastsim check                            # the simulator against values that Python computes
make -C fastsim example                          # assemble, link and run a small program
```

The scripts `encoding/check_*.py` compare with `vspa2-as` and need NXP's toolchain.

## Where the content comes from

- **Encoding tables:** learned from the output of NXP's assembler `vspa2-as` (toolchain 14.00 beta, a public NXP
  download; NXP's software list names it as a GNU assembler under GPL-3.0-or-later). Its source was not used. The first
  version of the tables also used NXP's disassembler; the present tables were learned again without it (28 forms were added later in the same way). See
  ENCODING.md, section 7.
- **Operand names:** mostly from the operand lists in NXP's VSPA-16SP instruction set manual, public in
  [vspa-agent-skills](https://github.com/nxp-agentic-ai/vspa-agent-skills) under NXP's own licence, which is not an
  open-source licence.
- **Timing rules:** from that manual, and from test programs run on NXP's simulator ccssim2 (63_4 and 63_5, public
  NXP downloads) and partly on an LA9310 board. The rules were first tried out on more kernels than
  the ones included here, some of them not public; none of their code is in this repository.
- **Simulator:** its rules were found by comparing programs with NXP's simulator ccssim2 and from the manual. Its larger instruction table was learned
  from the output of `vspa2-as`, like the one in `encoding/`.
- No file of the manual, the toolchain or the simulator is included.

## Licence

Apache-2.0 (see [LICENSE](LICENSE)). The kernels in `tests/timing/corpus/` keep their own licences, see
[PROVENANCE.md](tests/timing/corpus/PROVENANCE.md).
