# fastsim: linked VSPA2 programs, translated to C

A simulator for long tests. It translates a linked program to C, compiles it with gcc and runs it; values and cycles are meant to be those of
NXP's instruction set simulator (ISS). It is a test tool: it proves nothing, and it was compared **with NXP's simulator, not with the chip**.
How it works and what was compared: [docs/FASTSIM.md](../docs/FASTSIM.md).

## Use, without any NXP tool

Needed: Linux on x86-64, gcc, Python 3.10 or later. The processor needs AVX2 (`grep -m1 avx2 /proc/cpuinfo`). If it
has AVX-512 (F, BW, DQ and VL), that is used and is faster; `FASTSIM_VECTORS=avx2` or `avx512` chooses. On a processor without both it says so and stops; the tests then count as skipped.

```
make check                                                 # does it work on this machine?
make example                                               # assemble, link and run example/sum.sx; needs `lake build` first
python3 -I build.py PROGRAM.elf OUT.so                     # translate; lists where a run would stop, and why
```

The input is a linked program, from `../scripts/vspa_link.py` or NXP's linker. That small linker takes objects of `vspa-as -o`, puts code from address 0 and data behind it, and
refuses what it doesn't know: libraries, IPPU code, linker scripts. Set control registers 22 and 4 first, as the example does. Translations are kept in `~/.cache/fastsim`.

```python
import fastsim
m = fastsim.Model()
entry, symbols = m.load_elf("image.elf")
m.boot(entry)
m.run(1000)                                                # at least 1000 steps of two cycles, on to the next jump backwards
print(m.cycles(), m.read_words(symbols["answer"], 4))
```

## What it refuses

It never guesses. An instruction, mode or value without a compared rule ends the run at that place, with `Unsupported`, the address, the instruction and the reason. A path
of the translator that no random program has compared (`covered.txt`) is refused before the run; `--allow-untested` of `build.py` takes it with a warning.

Not in this version: DMA, mailbox registers and the FECU; the NCO; `rcp`, `rrt`, `log2`; conversions between fixed and floating point in the ALU; `set.range`;
`loop_break`; `ld.br`, `ld.replace`, `ld.qam`; conditional loads and stores; programs that change their own code. The host can only write the memory and give the go.

## The compiler's limits

A compiler gets at most 4 GB of address space and 600 s (`FASTSIM_CC_MEMORY` in GB, `FASTSIM_CC_SECONDS`). Up to 8 run side by side (`FASTSIM_JOBS`), fewer where they could
together take more than half of the machine's memory. One that comes to a limit is ended with all it has started, and the program is
refused with a message such as `the compiler came to its limit of 4 GB (FASTSIM_CC_MEMORY) or 600 s (FASTSIM_CC_SECONDS)`. A function of more than 5 MB of C is not given to the
compiler at all: `a function of 7 MB of C is too large for the compiler`.

## Tests

`make check` runs small programs and three kernels (`bench/kernels/`) against values that Python computes, the functions of `avx2.h` against the AVX-512 instructions where the
processor has both, the decoder, the refusals and the compiler's limits. The random programs that were compared with NXP's simulator, and the planted errors that these comparisons
had to find, need NXP's tools and are not in this repository; what they gave is in [docs/FASTSIM.md](../docs/FASTSIM.md).
