# SPDX-License-Identifier: Apache-2.0
"""A test without any NXP tool: programs assembled by encoding/asm.py, translated, run, and and compared with what Python computes.

    python3 -I own.py [NAME...]         # NAME: of a test below; without one all

It shows that the translation works on this machine. That it does what the core does is shown only by the comparisons with NXP's
simulator (docs/FASTSIM.md)."""
import math
import os
import random
import struct
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.normpath(os.path.join(HERE, ".."))
MODEL = os.path.normpath(os.path.join(TOP, ".."))
sys.path[:0] = [TOP, os.path.join(MODEL, "encoding")]
import asm             # noqa: E402
import build           # noqa: E402
import decode          # noqa: E402
import fastsim         # noqa: E402
import translate       # noqa: E402

DATA = 0x400                                    # byte address of the data
LDM = 0x030000000000001C                                         # ldm g0, g1, g2, [sp]
PARK = "    done;\n    nop;\n    nop;\n    nop;\n"      # a go starts the program again at address 0


def image(text, path, data=b""):
    """the text at address 0, `data` at DATA -> an ELF file with these two sections"""
    code = asm.assemble_text("    .section .text\n    set.creg 22, 0;\n    set.creg 4, 0;\n" + text)[0][".text"]
    names, body = b"\0.text\0.data\0.shstrtab\0", b""
    heads = [(0,) * 10]
    for name, kind, flags, at, b in ((1, 1, 6, 0, code), (7, 1, 3, DATA, data), (13, 3, 0, 0, names)):
        heads.append((name, kind, flags, at, 52 + len(body), len(b), 0, 0, 1, 0))
        body += b + bytes(-len(b) % 4)
    with open(path, "wb") as f:
        f.write(b"\x7fELF\x01\x01\x01".ljust(16, b"\0") + struct.pack("<2H5I6H", 2, 0x40C8, 1, 0, 0, 52 + len(body), 0, 52, 0, 0, 40, len(heads), 3))
        f.write(body + b"".join(struct.pack("<10I", *h) for h in heads))
    return path


def started(path):
    m = fastsim.Model()
    m.boot(m.load_elf(path)[0])
    return m


def scalar(tmp):
    """a loop, and a go that runs the program once more: sums and cycles"""
    m = started(image("""
    mv g5, 1;
    mvip 2, g5, -1;                 // takes the go; it would stay
    mv a0, 512;
    nop;
    ld g1, [a0];
    mv g2, 0;
    nop;
    nop;
    set.loop 7, 2;
    nop;
    add g2, g2, g1; loop_begin;
    add g1, g1, 3; loop_end;
    st [a0], g1;
    st [a0+2], g2;
""" + PARK, os.path.join(tmp, "scalar.elf"), struct.pack("<2I", 5, 0)))
    x = 5
    for _ in range(3):
        assert m.run(200) == 0, m.terminal
        want = [x + 21, sum(x + 3 * k for k in range(7))]
        got = [int(w) for w in m.read_words(DATA, 2)]
        assert got == want, f"{got}, not {want}"
        x += 21
        m.write_reg(2, 1)
    return "a loop and two wake-ups"


def parted(tmp):
    """a `set.loop` with its count from a register, and its loop more bundles behind it than a function of the C text takes in one stretch"""
    m = started(image("""
    mv a0, 512;
    mv g2, 0;
    nop;
    ld g1, [a0];
    nop;
    nop;
    nop;
    set.loop g1, 1;
""" + "    nop;\n" * translate.SPLIT + """
    add g2, g2, 3; loop_begin; loop_end;
    st [a0+2], g2;
""" + PARK, os.path.join(tmp, "parted.elf"), struct.pack("<2I", 7, 0)))
    assert m.run(400) == 0, m.terminal
    got = int(m.read_words(DATA + 4, 1)[0])
    assert got == 21, got
    return "a loop far behind its set.loop"


def steps(tmp):
    """`run(n)` goes on for n steps of two cycles at least: the first call, the second, and with a go that nobody takes"""
    head = "    mv a0, 512;\n    mv g1, 0;\n    nop;\n"
    at = len(asm.assemble_text("    .section .text\n" + head + "_loop:\n    nop;\n")[0][".text"])     # one word less for the nop, one more for what image() puts first
    counting = head + "_loop:\n" + f"    add g1, g1, 1;\n    st [a0], g1;\n    jmp {at // 4};\n    nop;\n    nop;\n"
    for name, text in (("a loop", counting), ("a go that stays", "    mv a0, 512;\n    nop;\n    ld g1, [a0];\n    nop;\n    nop;\n    nop;\n    add g1, g1, 1;\n    st [a0], g1;\n" + PARK)):
        m = started(image(text, os.path.join(tmp, "steps.elf"), bytes(4)))
        m.write_reg(2, 1)
        before = 0
        for call_ in (1, 2):
            now = m.cycles()
            assert m.run(400) == 0, m.terminal
            count = int(m.read_words(DATA, 1)[0])
            assert now + 800 <= m.cycles() < now + 840, f"{name}, call {call_}: from cycle {now} to {m.cycles()}"
            assert count - before > 40, f"{name}, call {call_}: {count - before} rounds"
            before = count
    return "run(n) goes on for n steps"


def kernel(name):
    """the text of one of our kernels without its label and its return, to stand between a start and a `done`"""
    text = open(os.path.join(HERE, "kernels", name + ".sx")).read()
    assert text.count("rts;") == 1
    return "".join(x + "\n" for x in text.replace("rts;", "").replace(f"_own_{name}:", "").splitlines() if not x.lstrip().startswith("."))


def half_fixed(v):
    """an exact number as a sign and 15 bits"""
    n = abs(v) * 32768
    assert n == int(n) < 32768
    return int(n) | (v < 0) << 15


def same_halves(got, want):
    """half-words of numbers; the sign of a zero is free here"""
    bad = [i for i, (g, w) in enumerate(zip(got, want)) if g != w and (g | w) & 0x7FFF]
    assert not bad, f"half-word {bad[0]}: {got[bad[0]]:#x}, not {want[bad[0]]:#x}"


def halves(m, at, n):
    return [int(w) >> s & 0xFFFF for w in m.read_words(at, n // 2) for s in (0, 16)]


def call(name, tmp, sizes, data, n):
    """our kernel `name` with a1, a2 at the input buffers of these sizes (half-words) and a0 behind them -> (the model at its end, the address of the output)"""
    a1 = DATA // 2
    a2, a0 = a1 + sizes[0], a1 + sum(sizes)
    start = f"    mv a1, {a1};\n    mv a2, {a2};\n    mv a0, {a0};\n    mv g0, {n};\n    nop;\n    nop;\n    nop;\n"
    m = started(image(start + kernel(name) + "    nop;\n" * 8 + PARK, os.path.join(tmp, name + ".elf"), data))
    assert m.run(400) == 0, m.terminal
    return m, 2 * a0


def product(tmp):
    """own_cmul_conj_sf: conj(h) f for 64 elements"""
    h = [(((5 * i) % 13 - 6) / 16, ((3 * i) % 11 - 5) / 16) for i in range(64)]
    f = [(((7 * i) % 9 - 4) / 8, ((2 * i) % 7 - 3) / 8) for i in range(64)]
    m, at = call("cmul_conj_sf", tmp, (256, 256), struct.pack("<256f", *(x for v in (h, f) for z in v for x in z)), 2)
    same_halves(halves(m, at, 128), [half_fixed(x) for (a, b), (c, d) in zip(h, f) for x in (a * c + b * d, a * d - b * c)])
    return "the kernel own_cmul_conj_sf, 64 elements"


def sums(tmp):
    """own_add_sf on numbers in single precision whose exact sums have more than 24 bits: they have to be cut toward zero"""
    rnd = random.Random(3)
    a, b = ([rnd.choice((-1, 1)) * (1 << 23 | rnd.getrandbits(23)) * 2.0 ** (rnd.randrange(-6, 3) - 23) for _ in range(64)] for _ in range(2))

    def cut(x):                                 # x is exact in double precision
        unit = 2.0 ** (math.frexp(x)[1] - 24)
        return math.trunc(x / unit) * unit
    want = [cut(x + y) for x, y in zip(a, b)]
    assert sum(w != x + y for w, x, y in zip(want, a, b)) > 30
    m, y = call("add_sf", tmp, (384, 384), struct.pack("<64f", *a) + bytes(512) + struct.pack("<64f", *b) + bytes(512 + 256), 2)
    got = [struct.unpack("<f", struct.pack("<I", int(w)))[0] for w in m.read_words(y, 64)]
    assert got == want, next(f"word {i}: {g}, not {w}" for i, (g, w) in enumerate(zip(got, want)) if g != w)
    return "the kernel own_add_sf, 64 sums that are cut"


def filtered(tmp):
    """own_fir16: 16 real taps, 64 complex samples"""
    x = [[((7 * i + 11 * p) % 41 - 20) / 256 for p in (0, 1)] for i in range(128)]
    h = [((5 * k) % 13 - 6) / 128 for k in range(16)]
    data = [half_fixed(v) for z in x for v in z] + [half_fixed(v) for v in h] + [0] * 48
    m, at = call("fir16", tmp, (256, 64), struct.pack(f"<{len(data)}H", *data), 2)
    same_halves(halves(m, at, 128), [half_fixed(sum(h[k] * x[j + k][p] for k in range(16))) for j in range(64) for p in (0, 1)])
    return "the kernel own_fir16, 64 samples"


def decoder(tmp):
    """texts from our assembler are read back; an `ldm` or `stm` without a register is no instruction"""
    dec = decode.Decoder()
    for text, want in (("or g0, g0, g0;", ("or", ("g0", "g0", "g0"))), ("set.VRAptr rSt, 22;", ("set.vraptr", ("rSt", 22))),
                       ("sub.hi g0, g0, g0;", ("sub.hi", ("g0", "g0", "g0"))), ("ld g0, [sp+4];", ("ld", ("g0", ("mem", "sp", 1, 4, False))))):
        word = int.from_bytes(asm.assemble_text(f"    .section .text\n    {text}\n")[0][".text"][:8], "little")
        assert dec.word(word)[0] == [want], f"{text} {dec.word(word)}"
    assert dec.word(LDM) == [[("ldm", ("g0", "g1", "g2", ("mem", "sp", 1, 0, False)))]], dec.word(LDM)
    for word in (0x0300000000000000, 0x0340000000000000):
        try:
            got = dec.word(word)
        except decode.Unknown:
            continue
        raise AssertionError(f"{word:016x} was read as {got}")
    return "the decoder"


def symbols(tmp):
    """a global symbol counts before a local one of the same name, wherever the two stand; a local one alone is found too"""
    strings, table = b"\0count\0own\0", bytes(16)
    for name, address, binding in ((1, 0x100, 0), (7, 0x300, 0), (1, 0x200, 1)):
        table += struct.pack("<IIIBBH", name, address, 4, binding << 4 | 1, 0, 1)
    names, body, heads = b"\0.symtab\0.strtab\0.shstrtab\0", b"", [(0,) * 10]
    for name, kind, link, info, entry, b in ((1, 2, 2, 3, 16, table), (9, 3, 0, 0, 0, strings), (17, 3, 0, 0, 0, names)):
        heads.append((name, kind, 0, 0, 52 + len(body), len(b), link, info, 1, entry))
        body += b + bytes(-len(b) % 4)
    path = os.path.join(tmp, "symbols.elf")
    with open(path, "wb") as f:
        f.write(b"\x7fELF\x01\x01\x01".ljust(16, b"\0") + struct.pack("<2H5I6H", 2, 0x40C8, 1, 0, 0, 52 + len(body), 0, 52, 0, 0, 40, len(heads), 3))
        f.write(body + b"".join(struct.pack("<10I", *h) for h in heads))
    got = decode.read_elf(path)[2]
    assert got == {"count": 0x200, "own": 0x300}, got
    return "global symbols before local ones"


def refused(tmp):
    """an instruction without a rule and a register nobody has written: a message with its name"""
    for text, name in (("    mv a0, 0;\n    set.range a0, a4, g0;\n", "set.range"), ("    st.laddr [a0]+1;\n", "st")):
        try:
            code = started(image(text + PARK, os.path.join(tmp, "refused.elf"))).run(100)
        except fastsim.Unsupported as e:
            assert name in str(e), str(e)
        else:
            raise AssertionError(f"{name} was taken ({code})")
    return "refusals name the instruction"


def limits(tmp):
    """the compiler gets no more C, memory and time than the limits, and nothing of it is left"""
    path = image("    nop;\n" + PARK, os.path.join(tmp, "limits.elf"))
    memory, seconds, unit, cc = build.MEMORY, build.SECONDS, build.UNIT, os.environ.get("CC")
    try:
        build.UNIT = 100
        expect(path, tmp, "too large for the compiler")
        build.UNIT, build.MEMORY = unit, 40 << 20
        expect(path, tmp, "FASTSIM_CC_MEMORY")
        build.MEMORY, build.SECONDS = memory, 1
        slow = os.path.join(tmp, "slow")        # a compiler that starts another program and waits
        with open(slow, "w") as f:
            f.write(f"#!/bin/sh\nsleep 1000 &\necho $! >> {tmp}/children\nwait\n")
        os.chmod(slow, 0o700)
        os.environ["CC"] = slow
        expect(path, tmp, "FASTSIM_CC_SECONDS")
        time.sleep(0.2)
        for pid in open(os.path.join(tmp, "children")).read().split():
            state = subprocess.run(["ps", "-o", "stat=", "-p", pid], capture_output=True, text=True).stdout.strip()
            assert state[:1] in ("", "Z"), f"process {pid} of the compiler goes on ({state})"
    finally:
        build.MEMORY, build.SECONDS, build.UNIT = memory, seconds, unit
        os.environ.pop("CC", None) if cc is None else os.environ.update(CC=cc)
    return "the limits of the compiler"


def vectors(tmp):
    """the functions of avx2.h against the AVX-512 instructions, and the three kernels again with them. On a processor with AVX2 only the other tests have run
    with them, and there is nothing to compare with"""
    if build.vectors() != "avx512":
        return f"nothing to compare avx2.h with: this runs with {build.vectors()}"
    exe = os.path.join(tmp, "avx2_same")
    subprocess.run([os.environ.get("CC", "gcc"), "-O1", *build.flags(), "-Wno-psabi", "-I", build.HERE, os.path.join(build.HERE, "bench", "avx2_same.c"), "-o", exe], check=True)
    r = subprocess.run([exe], capture_output=True, text=True)
    assert r.returncode == 0, r.stdout
    before = os.environ.get("FASTSIM_VECTORS")
    os.environ["FASTSIM_VECTORS"] = "avx2"
    try:
        product(tmp), filtered(tmp), sums(tmp)
    finally:
        os.environ.pop("FASTSIM_VECTORS") if before is None else os.environ.update(FASTSIM_VECTORS=before)
    return "the functions for AVX2: " + r.stdout.strip() + "; the three kernels with them"


def expect(path, tmp, name):
    try:
        build.build(path, os.path.join(tmp, "limits.so"))
    except fastsim.Unsupported as e:
        assert name in str(e), str(e)
    else:
        raise AssertionError(f"no message about {name}")


def main(names):
    missing = fastsim.machine()
    if missing:
        print(f"SKIPPED: {missing}")
        return 77
    with tempfile.TemporaryDirectory(prefix="fastsim-own-") as tmp:
        os.environ["XDG_CACHE_HOME"] = tmp      # translated anew, not what an earlier run left
        for test in (decoder, symbols, scalar, parted, steps, product, filtered, sums, vectors, refused, limits):
            if not names or test.__name__ in names:
                print("ok ", test(tmp), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
