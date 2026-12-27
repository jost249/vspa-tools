# A fast simulator: linked VSPA2 programs translated to C

`fastsim/` reads a linked program, translates it to C, compiles and runs it. It is made for tests that are too long for NXP's instruction set
simulator (ISS). **It is a test tool.** It proves nothing: what it does is checked by comparison with the ISS on
the programs and inputs named below, and nothing is known about others. It was not compared with a chip.

```
program.elf ─ decode.py ─ bundles ─ translate.py + scalar.py + vector.py ─ C ─ gcc ─ run.py
```

    python3 -I fastsim/build.py PROGRAM.elf OUT.so            # translate and compile; then run.Sim("OUT.so", "PROGRAM.elf").run(...)

`fastsim.py` has a class `Model`. `run(n)` stops only where the program
jumps backwards or sleeps, so it may go further than n steps. A test that has to look every few cycles needs another simulator. How to use it, without any NXP tool, and
the limits of the compiler are in [fastsim/README.md](../fastsim/README.md).

| file | what it does |
|---|---|
| `decode.py`, `program.py` | words to bundles, with a table of instructions (`vspa2_insns.json`, in the form of the one in `encoding/`, but with more entries) read backwards; every bit has to be accounted for. `more_insns.json`: further forms, learned from the output of NXP's assembler in the same way |
| `translate.py` | blocks, jumps, calls, hardware loops, cycles; knows nothing of single instructions |
| `scalar.py`, `flow.py`, `ip.py` | registers, ALU, flags, scalar loads and stores, stack; `set.loop`; IP registers |
| `vector.py` | reads, modes, precisions, AU operations, writes, vector loads and stores, pointers |
| `rt.h`, `host.h` | the run-time state and the lane arithmetic; the go, sleep and the cycle counter |
| `avx2.h` | for a processor without AVX-512: the functions that `rt.h` uses, each with two vectors of 256 bits |
| `build.py`, `run.py`, `fastsim.py` | compile; load and run, with the host's side in Python |
| `bench/`, `example/` | the tests and an example without NXP's tools |

**Method.** The translator runs the bundles on names: a pipeline stage holds the name of a C variable, and moving a value one stage on renames it. What is
known at translation time (the next bundle, loops and jumps under way, register writes that have not landed, modes, precisions, pointers into the vector
registers) is the key of a basic block, so a loop is peeled until its key repeats. A loop with its count at run time that moves a pointer is followed for 64
rounds; a run that needs more ends there. One C function per called address and state at the call; recursion is unrolled up to the 16 return addresses that the
core keeps, or until it is too much code.

**Time.** A bundle is a cycle. No stall has been seen on this ISS, so cycles are counted at translation time.

**Lanes.** A lane is the 32 bits of a single-precision number. The fast path uses the processor's own arithmetic, rounding toward zero, subnormals read and
written as zero. That gives the core's result unless a number with exponent 255 or an overflow occurs; both show in the result, and then the operation is
done again by a slow path in double precision with the core's rules.

**AVX-512 or AVX2.** `rt.h` is written with 73 functions of AVX-512. `build.py` compiles it for that where the processor has it, else with `avx2.h`, in which each of these
functions has the same name and gives the same bits. The C text of the program is the same. AVX2 can't say in an instruction that a result is cut toward zero, so there the
control register says it. `bench/avx2_same.c` compares every function with its AVX-512 instruction on 20,000 random and special operands, and 14 planted errors
were all found. On one processor that has both, three receiver programs ran at 32 to 43 M cycles/s with AVX2 and at 55 to 66 with AVX-512, the test's own time left out.

**What is not known yet.** The first `wr` and `ld.r` of a pipelined loop come before there is a result or a line. What they write is marked as not known; it may be
written over, and a use of it is a stop.

**What decides correctness.** The rules come from a machine model that was made for work with the Rattle language on this core and is not in this repository, each measured on the ISS. The model is not run and not trusted
here: a translated program counts as checked only when the ISS gave the same data memory, registers and number of cycles. Tests: the example programs and
kernels; random programs with values at the borders of the formats; the first cycle in which the two part; and planted errors, each of which has to be found.
`covered.txt` lists the paths of the translator that random programs went through with the same results as on the ISS. Others are refused unless
`--allow-untested` is given. A path is a form with its kinds of operands, a mode or a way of the control flow; not every combination of them was compared.

**What was compared**, with the ISS only (December 2026), before the correction of hardware loops described below. The programs named here are not in this repository, except the three
kernels in `fastsim/bench/kernels/`. This table is for the translation with AVX-512; what was done with AVX2 is below it:

| programs | amount | different |
|---|---|---|
| examples and kernels of our own | 45: 42 equal, 2 refused, 1 without an image | 0 |
| random scalar programs | 160 programs, 1,920 cases, 1.1 M cycles | 0 |
| random control flow | 150 programs, 9.0 M cycles, and 65 written by hand | 0 |
| random AU programs | 94 images, 2,577 cases, 312,000 cycles | 0 |
| go, sleep and wake-up | 30 programs, 2,163 turns | 0 |
| images that were not made for this test, from the reset for 60,000 cycles, or up to about 50,000 more where a loop was under way | 1,293: 841 equal, 452 came to a stop or gave no result | 0 |
| words against NXP's disassembler | 104,099: 5 refused by both | 0 |

This page said 863 of the 1,293 before. That was wrong: 158 of these images had run for fewer cycles, and 22 of them come to a stop before cycle 60,000.

With AVX2 this was compared with the ISS, and nothing else:

| programs | amount | different |
|---|---|---|
| random AU programs | 40 images, 1,032 cases, 125,000 cycles | 0 |
| random scalar programs | 20 programs, 240 cases, 143,000 cycles | 0 |
| random control flow | 20 programs, 1.2 M cycles, and 65 written by hand | 0 |
| the first messages of three message programs | 100 each of ofdm, detect and symbol | 0 |

The images of others, the go and sleep programs and the 101 planted vector errors were not repeated with AVX2. The kernels were run with it against their reference values.

**The kernels.** 27 kernels, each made to a program with our assembler and linker, gave their reference values with AVX-512 and with AVX2. The programs were also run on the ISS: at each
of 60 calls per kernel, 1,620 in all, registers, data memory and cycle were the same (AVX-512).

Where a run came to a stop, what it did before was not compared. Of 196 planted errors in the translator (47 scalar, 101 vector, 33 flow, 15 host) the tests found
all; a few of them show as a run that breaks off, not as a wrong value. That depends on the programs: with other random ones 1 of the 101 was missed, because no image had its form. The 4 in the decoder are found
by the test words of `make check`. One of them, a decoder without the check for bits outside of the fields, read no word wrongly in our search; it refuses words that have
a meaning. Two long runs gave no
wrong answer: 200,000 messages with OFDM symbols (89.8 M cycles) and 100,000 with a detection (147.0 M cycles). Their first 300 and 100 messages were run on both
sides, the others are compared with a formula in Python. The largest compiler run of 161 images took 1.3 GB; the limit is 4 GB.

**The tests in the repository.** `make -C fastsim check` needs no NXP tool and takes seconds to minutes: small programs and three kernels against values that Python computes, the functions of
`avx2.h`, test words for the decoder, programs that have to be refused, and the limits of the compiler. The random
programs and the planted errors of this page need NXP's tools and are not in this repository.

**The limits of the compiler** (`MEMORY`, `SECONDS` and `UNIT` in `build.py`): 4 GB of address space and 600 s for one gcc, 5 MB of C for one function. Without them one
function with a long peeled loop took more than 100 GB. A program that comes to a limit is refused with a message that names it (fastsim/README.md), and gcc is ended with all it has
started; `make check` tests the three limits.

What such a comparison sees: a program is compared at its end (cycles, program counter, scalar registers, data memory), and only if that differs, or if it ends in an odd
cycle, step by step. The vector registers are seen only through what a program stores. So an error whose traces are gone at the end is not seen: the random programs
store their intermediate results for that reason. The ISS steps two cycles at a time; what is wrong in an odd cycle alone, and right again in the next one, shows in
neither way, and what the host writes in an odd cycle was not compared.

**Refused**, with the address and the instruction, never guessed:
- words, forms, modes and control register values without a measured rule: the NCO, the tables behind `rcp`, `rrt` and `log2`, conversions between fixed and
  floating point in the ALU, `set.range`, `loop_break`; bundles where two writes meet and the order is not known;
- bundles in which chip and ISS are known to differ: the simulator follows neither side;
- a pointer into the vector registers that comes from a general register, where its value is not known at translation time;
- jumps out of a hardware loop or in the delay slots of a jump; loops without a size of their own;
- code that changes itself, IPPU code. IP registers go to a host function; without one that knows the register the run ends there.

**Corrected since the comparison.** If a `set.loop` and the body of its loop came into different functions of the C text, gcc refused the text (`loopn` undeclared) and the program did not
run. It happened in 4 of 40 random programs, never with a wrong result. The correction declares the count in the second function too; the random programs of the table were not repeated after it.

A refused bundle does not stop the translation: the C code has a stop there, `build.py` lists it, and a run that comes to it ends with its address
(`E_REFUSED`). At run time the same holds for the rest: an access outside the data memory, a jump to an address that is no known target or a loop count above 65,536 ends the run with an
error code. A stop is a result; a wrong number would be a fault of the simulator.

**NXP material.** Translation and run need none. Values that the ISS computes from tables of its own (the samples of the NCO) are not in the repository, and the simulator
refuses what needs them.
