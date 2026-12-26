# SPDX-License-Identifier: Apache-2.0
"""VSPA2, 16 AU: the meaning of one bundle, for translate.py: the scalar instructions (scalar.py) and the vector unit. The rules are those of
the machine model of the Rattle work for this core (not in this repository), and what was measured on the ISS for forms that the machine does not have (fill.h/d/q,
mv.h/d/q, mv R,R, clr R, the other rotations, mvB.VRAptr, the set of all five pointers). Where the machine stops, this raises Unsupported or, where
only the run can tell (the offset of a split load, the address of st.w), the run ends with E_REFUSED. bench/random_vector.py compares with the ISS.

Stages (names of C variables in st.values; "K" is the bundle at hand):
  s0n s1n s2n     source values read in K-1; s0c s1c s2c: the newest ones read in K-2 or before, which an AU operation takes
  acc             the newest AU result; r1 r2 r3: the results of K-1, K-2, K-3; out: the newest one of K-4 or before, which `wr` writes
  l1 l2 data      lines loaded in K-1, K-2, K-3 or before (`data`, the data register), with o1 o2 odata, the offset in the line (half-words)
  mvr             the value of a `mv R, R` of K-1, which lands at the end of this bundle
  rev_aX          the address that the next st.w.br through aX stores at
Known at translation time (st.static): the pointers (rag_*), modes m0 m1 m2, precisions p0 p1 p2 pa pv, Vprec before each of the last six
bundles h1 .. h6, the kind of each result k_*, the rotation modes, the control registers, mvr (the register that the mv R writes), br_aX."""
import re

import flow            # noqa: F401  (they put their rules beside those of scalar.py)
import ip              # noqa: F401
from scalar import ADDRESS, Scalar, is_reg, rule
from translate import State, Unsupported, unk

PORTS = ("rS0", "rS1", "rS2", "rV", "rSt")
BITS = {"rS0": 9, "rS1": 9, "rS2": 9, "rV": 9, "rSt": 3}
PREC = ("single", "half", "half_fixed")
AU = ("rmad", "rmac", "cmad", "cmac", "mads", "maf", "clr.au")
WR = ("wr.straight", "wr.hlinecplx", "wr.fft1", "wr.fft2", "wr.fft3")   # wr.fft4 has the code of wr.straight, wr.fftn that of wr.fft1
SETS = ("clr.vra", "set.prec", "set.smode", "set.vraptr", "set.vraincr", "set.vrarange1", "set.vrarange2", "set.rot", "set.br")
LDR = ("ld.r", "ld.h2l", "ld.l2h", "ld.l2h_h2l", "ld.h2l_l2h", "ld.h2h", "ld.l2l")
THROUGH = ("fill.w", "fill.h", "fill.d", "fill.q", "mv.w", "mv.h", "mv.d", "mv.q")      # writes through rV
STAGES = ("s0n", "s1n", "s2n", "s0c", "s1c", "s2c", "acc", "r1", "r2", "r3", "out", "l1", "l2", "data", "o1", "o2", "odata")
KINDS = ("k_acc", "k_r1", "k_r2", "k_r3", "k_out")
FORGET = tuple("rag_" + p for p in PORTS) + ("m0", "m1", "m2", "p0", "p1", "p2", "pa", "pv", "h1", "h2", "h3", "h4", "h5", "h6", "rot", "rol") + KINDS
ONE, ZERO = "one", "zero"                       # source lanes that are constants
C_REGS = {**{f"{k}{i}": ("uint32_t", f"S->{k}[{i}]") for k, n in (("a", 20), ("g", 12)) for i in range(n)},
          "sp": ("uint32_t", "S->sp"), "fl": ("uint32_t", "S->flags"), "loopn": ("uint32_t", "S->loopn")}


# ── the source modes: lane i of 64 -> (lane of the type converter, negated), or ONE, ZERO ──
def lanes(port, mode, prec, off, order=0):
    """off: where the pointer stands in the line, in half-words; order: control register 24. `readPort` of Step.lean"""
    single = prec == "single"
    half_of_line = 0 if single else off // 32
    element = 2 * (off // 4) if single else 2 * (off // 2)                 # the complex element at the pointer, as a lane
    h = 32 * half_of_line
    if mode == "straight":
        return [(i, 0) for i in range(64)]
    if mode == "zeros":
        return [ZERO] * 64
    if mode == "real1":
        return [ONE] * 64
    if mode == "hword":
        return [((off // 2 if single else off) % 64, 0)] * 64
    if mode == "hlinecplx":
        k = [i // 4 + 16 * half_of_line for i in range(64)]
        return [((2 * k[i] + (i % 4 in (1, 2)), int(i % 4 == 1)) if port == 0 else (2 * k[i] + i % 2, 0) if port == 1 else
                 ((2 * k[i] + i % 4 // 2, 0) if i % 2 == 0 else ZERO)) for i in range(64)]
    if mode == "interp2nr" and port == 1:
        if order > 6:
            raise Unsupported(f"S1interp2nr with creg 24 = {order}")
        n = 2 ** order
        a = 64 // n
        o = (off // 2 if single else off) // a * a
        return [((i // n + o) % 64, 0) for i in range(64)]
    if mode == "interp2nc" and port == 1:
        if order > 6:
            raise Unsupported(f"S1interp2nc with creg 24 = {order}")
        if order >= 5:
            return [(i, 0) for i in range(64)]
        start = (off // 4 if single else off // 2) // (16 >> order) * (16 >> order)
        return [(2 * (start + i // 2 // 2 ** (order + 1)) % 64 + i % 2, 0) for i in range(64)]

    def lane(i):
        q = i % 4
        if mode in ("word", "group2nc") and port == 0:
            return (element, 0) if q in (0, 3) else (element + 1, int(q == 1))
        if mode == "i1r1" and port != 1:
            return (element + i % 2, 0)
        if mode == "i1i1r1r1" and port == 0:
            return (element + q // 2, 0)
        if mode == "cplx1":
            return ONE if (q in (0, 3) if port == 0 else i % 2 == 0 if port == 1 else q == 0) else ZERO
        if mode == "i1i2r1r2" and port == 2:
            return (4 * (i // 4) + (2, 0, 3, 1)[q], 0)
        if mode == "i2i1r2r1" and port == 1:
            return (4 * (i // 4) + (0, 2, 1, 3)[q], 0)
        if mode == "r2c" and port == 1:
            return (i // 2 + h, 0)
        if mode == "r2c_re0" and port == 1:
            return ZERO if i % 2 == 0 else (i // 2 + h, 0)
        if mode == "r2c_im0" and port == 1:
            return ZERO if i % 2 == 1 else (i // 2 + h, 0)
        if mode == "r2c_conj" and port == 1:
            return (i // 2 + h, i // 2 % 2)
        if mode == "real_conj" and port == 1:
            return (i, i % 2)
        if mode == "cplx_conj" and port == 1:
            return (2 * (i // 4) + i % 2 + h, i % 2)
        raise Unsupported(f"mode {mode} of S{port}")
    out = [lane(i) for i in range(64)]
    return [x if isinstance(x, str) else (x[0] % 64, x[1]) for x in out]


def imaginary(mode, i):
    """the S0 lanes that S0conj negates: the imaginary part of the element, wherever the mode puts it"""
    if mode in ("hlinecplx", "word", "group2nc", "cplx1"):
        return i % 4 in (1, 2)
    if mode == "i1i1r1r1":
        return i % 4 in (2, 3)
    return i % 2 == 1


# ── butterflies: control register 15 ──
def fft_set(old, v):
    """bit 1 of the value lets bit 0 into the first switch (FFT sources), bit 3 lets bit 2 into the second (results in one line)"""
    return (v % 2 if v // 2 % 2 else old % 2) + (v // 4 % 2 if v // 8 % 2 else old // 4 % 2) * 4


# with the first switch on, these codes of S0 and S2 mean fft<n> (0: fftn); the decoder gives the code the name it has with the switch off
FFT_OF = {0: {"hword": 0, "fft1": 1, "word": 2, "group2nc": 3, "real1": 4}, 2: {"i1r1": 0, "straight": 1, "cplx1": 2, "i1i2r1r2": 3, "real1": 4}}


def fft_element(n, b, m, v):
    """the complex element of butterfly m of fft<n>: u, or v; b: where the pointer stands in the line, in elements"""
    if n == 0:
        return 8 * (b // 16) + m
    d = 2 ** (n - 1)
    return 16 * (b // 32) + m // d * 2 * d + m % d + (d if v else 0)


def fft_lanes(port, n, b):
    out = []
    for i in range(64):
        e = i // 2
        m, im, minus, odd = e % 16 // 2, e >= 16, e % 2 == 0, i % 2 == 1
        if port == 0:
            out.append(((2 * fft_element(n, b, m, True) + (0 if im == odd else 1)) % 64, int(minus != (odd and not im))))
        else:
            out.append(((2 * fft_element(n, b, m, False) + int(im)) % 64, 0))
    return out


def fft_word(line, n, j):
    """the even result lane, by its half, that wr.fft<n> puts into element j"""
    c = j // 2
    if line:
        d = 1 if n == 0 else 2 ** (n - 1)
        return 16 * (j % 2) + 2 * (c // (2 * d) * d + c % d) + (1 if c // d % 2 == 0 else 0)
    return 16 * (j % 2) + 2 * (c % 8) + (1 if c < 8 else 0)


# item of set.Smode -> (port, mode)
MODES = {f"s{p}{m}": (p, m) for p, ms in (
    (0, ("straight", "hword", "hlinecplx", "real1", "zeros", "word", "group2nc", "i1i1r1r1", "cplx1", "fft1")),
    (1, ("straight", "hlinecplx", "real1", "cplx1", "interp2nc", "interp2nr", "r2c", "r2c_re0", "r2c_im0", "r2c_conj", "real_conj", "cplx_conj")),
    (2, ("straight", "hlinecplx", "real1", "zeros", "cplx1"))) for m in ms}
MODES.update({"s0group2nr": (0, "hword"), "s0i1r1i1r1": (0, "i1r1"), "s2i1r1i1r1": (2, "i1r1"), "s2i1i2r1r2": (2, "i1i2r1r2"), "s1i2i1r2r1": (1, "i2i1r2r1")})
SIGNS = ("s0conj", "s0chs", "s0abs")
# rotations: (first register, register count, half-words). ror: R0..R3; rol: R4..R7. A single register takes what comes in from its neighbour
ROTATIONS = {d: {f"r{r}r{r + 1}{d}{n}": (r, 2, n) for r in (lo, lo + 2) for n in (1, 2, 4, 8)} | {f"r{r}{d}{n}": (r, 1, n) for r in range(lo, lo + 4)
             for n in (1, 2, 4, 8)} for d, lo in (("r", 0), ("l", 4))}


class Junk(Unsupported):
    """a read of a vector register whose content is not known"""


class Target(Scalar):
    def __init__(self, creg=((4, 0), (22, 1))):
        self.tables, self.targets = {}, {}      # constant tables of the C code: content -> name; jump targets of a program
        self.reset = tuple(sorted(creg))

    # ── the state ──
    def prepare(self, program):
        self.jumped = {a[0] for b in program.bundles if isinstance(b, list) for m, a in b if m.split(".")[0] in ("jmp", "jsr") and isinstance(a[0], str)}
        self.starts = {a // 4 for a in program.at}
        # the offset in the data register is kept up to date only for a program that has a load that looks at it
        self.split = any(m in LDR and m != "ld.r" for b in program.bundles if isinstance(b, list) for m, a in b)
        self.lasth, self.storing = None, False

    def entry(self):
        """after a reset: nothing under way. Pointers, modes and precisions are taken to be unknown: no program may rely on them"""
        static = {k: "~~" + k for k in FORGET}      # "~k": the caller's, which a translation for its state would know
        static.update({k: None for k in KINDS})
        static.update(wq=(), fresh=(), direct=(), next=(), creg=self.reset, mvr=None, fftnew=0, junk=())
        return static, {}

    def forget(self, st):
        """the state at a call with marks for all of the vector unit"""
        out = st.copy()
        out.static.update({k: "~" + k for k in FORGET if k not in KINDS})
        for k in STAGES:
            if k in out.values:
                out.values[k] = "?" + k
                if "k_" + k in KINDS:
                    out.static["k_" + k] = "~k_" + k
        return out

    def remember(self, before, after):
        """the state behind a call of a unit that was translated for `forget(before)`: the marks that are left stand for what `before` has"""
        values = {}
        for k, v in after.values.items():
            values[k] = before.values[v[1:]] if unk(v) and v[0] == "?" else v
        return State(after.pc, {k: before.static[v[1:]] if isinstance(v, str) and v[0] == "~" else v for k, v in after.static.items()}, values)

    # ── registers between the State and C variables ──
    def locals(self, em):
        out = ["uint8_t *const mem = S->mem;", "const uint32_t mem_end = S->mem_end;"]
        for r in sorted(em.regs):
            out.append(f"V {r};" if r[0] == "R" else f"uint32_t {r};")
        return out

    def finish(self, em, lines):
        """the marks for loading and storing the registers become code for those that the unit uses"""
        load = " ".join(f"{r} = v_load(S->vra[{r[1:]}]);" if r[0] == "R" else f"{r} = {C_REGS[r][1]};" for r in sorted(em.regs))
        save = " ".join(f"v_store(S->vra[{r[1:]}], {r});" if r[0] == "R" else f"{C_REGS[r][1]} = {r};" for r in sorted(em.dirty))
        return [x.replace("@LOAD", load).replace("@SAVE", save) if "@" in x else x for x in lines]

    def prologue(self, em):
        em.dirty = set()
        self.load(em)

    def load(self, em):
        em.do("@LOAD")

    def registers(self, em, st):
        em.do("@SAVE")

    def epilogue(self, em, st):
        self.registers(em, st)
        em.do("S->cycles += cycles;")

    def trace(self, em, st, bundle):
        """the state at the start of a block, to the host"""
        em.do("if (S->trace) {")
        self.registers(em, st)
        em.do(f"S->trace(S, {bundle}, S->cycles + cycles);")
        em.do("}")

    def snapshot(self, em, bundle, done):
        em.do("if (S->trace) {")
        em.do("@SAVE")
        em.do(f"S->trace(S, {bundle}, S->cycles + cycles + {done}u);")
        em.do("}")

    def pointers_of(self, st):
        return tuple(st.static["rag_" + p] for p in PORTS)

    def loop_count(self, em):
        self.lvalue(em, "loopn")                # the set.loop may stand in the unit before this one
        return "loopn == 0 ? 65536u : loopn"

    def vreg(self, em, r, write=False):
        if not write and r % 8 in self.junk:
            raise Junk(f"R{r % 8} holds what a wr or ld.r wrote of something that is not known")
        name = f"R{r % 8}"
        em.regs.add(name)
        if write:
            em.dirty.add(name)
        return name

    def table(self, ctype, content):
        k = (ctype, tuple(content))
        if k not in self.tables:
            self.tables[k] = "T%d" % len(self.tables)
        return self.tables[k]

    def constants(self):
        return "".join(f"static const {t} {n}[{len(c)}] __attribute__((aligned(64), unused)) = {{ {', '.join(map(str, c))} }};\n"
                       for (t, c), n in self.tables.items())

    # ── the data register and the offset in it ──
    def half_address(self, em, x):
        """the half-word address that an access with this memory operand uses, before alignment, in a new variable"""
        if isinstance(x, int):
            return f"{x & ADDRESS}u"
        _, base, sign, i, post = x
        b = self.lvalue(em, base)
        if not post and i != 0:
            b += f" + {sign * i & 0xFFFFFFFF}u" if isinstance(i, int) else f" {'-' if sign < 0 else '+'} {self.lvalue(em, i)}"
        return em.new("uint32_t", f"({b}) & {ADDRESS}u", "h")[1]

    def note_store(self, em, h):
        """on the ISS every store puts bit 0 of its address into bit 0 of the offset in the data register, and the chip does not: after a store
        at an odd address a split load ends the run"""
        if self.split:
            em.do(f"S->oddst |= {h} & 1u;")

    def scalar(self, em, st, m, a, stores):
        self.em, self.lasth = em, None
        base = m.split(".")[0]
        if base in ("ld", "ldh") and len(a) == 2 and self.split:
            if self.incoming:
                raise Unsupported("two loads into the data register in one bundle")
            self.lasth = self.half_address(em, a[1])
        if base in ("st", "sth") and len(a) == 2 and self.split:
            self.note_store(em, self.half_address(em, a[0]))
        super().scalar(em, st, m, a, stores)

    def data_register(self, st):
        """a scalar load also brings its whole line into the data register, with the half-word address as offset"""
        if self.lasth is None:
            return
        em = self.em
        line = em.new("V", f"v_load(mem + (({self.lasth} & {ADDRESS & ~63}u) * 2u))", "l")
        self.incoming = (line, em.new("uint32_t", f"{self.lasth} & 63u", "o"))

    def flush(self, em, st):
        self.land(em, st)
        super().flush(em, st)

    def land(self, em, st):
        """a mv R that is still under way when the code goes back to the host"""
        if st.static["mvr"] is not None:
            em.do(f"{self.vreg(em, st.static['mvr'], True)} = {st.values.pop('mvr')[1]};")
            st.static["mvr"] = None

    # ── sources ──
    def known(self, st, *keys):
        out = []
        for k in keys:
            v = st.static[k]
            if isinstance(v, str) and v[0] == "~":
                raise Unsupported(f"{k} is not known here")
            out.append(v)
        return out if len(out) > 1 else out[0]

    def source(self, em, st, port, mode):
        """rd: VRA, pointer and precisions from before the bundle, the mode with this bundle's set.Smode"""
        name = "S%d" % port
        if isinstance(mode, str):
            raise Unsupported("rd without a known mode")
        mode, signs = mode
        prec, pa = self.known(st, "p%d" % port, "pa")
        rag = self.known(st, "rag_r" + name)
        if pa != "single":
            raise Unsupported(f"AU precision {pa}")
        r, off = rag[0] // 64 % 8, rag[0] % 64
        if self.creg(st, 15) % 2:
            if port == 1:
                if mode != "hlinecplx":
                    raise Unsupported(f"S1 in mode {mode} with the FFT switch on")
                ln = lanes(port, mode, prec, off)
            else:
                if mode not in FFT_OF[port] or signs:
                    raise Unsupported(f"{name} in mode {mode} {signs} with the FFT switch on")
                ln = fft_lanes(port, FFT_OF[port][mode], off // 2 if prec == "single" else off)
                mode = f"fft{FFT_OF[port][mode]}"
        else:
            ln = lanes(port, mode, prec, off, self.creg(st, 24))
            if mode.startswith("interp"):
                em.used.add(f"rd {name} {mode} order {self.creg(st, 24)}")
        if mode == "zeros" and set(signs) - {"abs"}:
            raise Unsupported("S0chs or S0conj with S0zeros (the ISS gives +0, the machine -0)")
        em.used.add(f"rd {name} {mode} {prec}" + "".join(" " + s for s in signs))
        neg = [0] * 64
        for i, x in enumerate(ln):
            if "abs" not in signs and not isinstance(x, str):
                neg[i] = x[1]
            if "chs" in signs:
                neg[i] ^= 1
            if "conj" in signs and imaginary(mode, i):
                neg[i] ^= 1
        em.vector = True
        if all(isinstance(x, str) for x in ln):
            e = "l_const(0x3f800000u)" if ln[0] == ONE else "l_const(0u)"
        else:
            idx = [0 if isinstance(x, str) else x[0] for x in ln]
            first = self.vreg(em, r)
            if prec == "single":
                second = self.vreg(em, r | 1) if any(j >= 32 for j in idx) else first
                e = f"l_words({first}, {second})"
                if len(set(idx)) == 1:
                    e = f"l_const(v_word({second if idx[0] >= 32 else first}, {idx[0] % 32}))"
                elif idx != list(range(64)):
                    e = f"l_order({e}, {self.table('uint32_t', idx)})"
            else:
                f = {"half": "half", "half_fixed": "fixed"}[prec]
                if len(set(idx)) == 1:
                    e = f"l_{f}1(v_hword({first}, {idx[0]}))"
                elif idx == list(range(64)):
                    e = f"l_{f}({first})"
                else:
                    e = f"l_{f}(v_order({first}, {self.table('uint16_t', idx)}))"
        for k, c in ((ZERO, "0u"), (ONE, "0x3f800000u")):
            m = sum(1 << i for i, x in enumerate(ln) if x == k)
            if m and m != (1 << 64) - 1:
                e = f"l_put({e}, {m:#x}ull, {c})"
        if "abs" in signs:
            e = f"l_abs({e})"
        m = sum(b << i for i, b in enumerate(neg))
        if m:
            e = f"l_neg({e}, {m:#x}ull)"
        return em.new("L", e, "s")

    # ── AU operations ──
    def take(self, st, k, what):
        v = st.values.get(k)
        if v is None or unk(v):
            raise Unsupported(f"{what} is not known here")
        return v[1]

    def operation(self, em, st, m):
        em.vector = True
        s = [st.values.get("s%dc" % p) for p in range(3)]
        need = {"rmad": (0, 1, 2), "cmad": (0, 1, 2), "mads": (0, 1, 2), "rmac": (0, 1), "cmac": (0, 1), "maf": (1, 2), "clr.au": ()}[m]
        for p in need:
            if s[p] is None or unk(s[p]):       # code has such an rmad beside its last store, for the next wr: only a use of the result is a stop
                return f"!the result of {m} on a source S{p} that was not read or is not known", "cplx" if m[0] == "c" else "real"
        s = [v[1] if v and not unk(v) else None for v in s]
        em.used.add(m)
        if self.creg(st, 15) and m not in ("cmad", "clr.au"):
            raise Unsupported(f"{m} with a switch of control register 15 on")
        if m == "clr.au":
            return em.new("L", "l_const(0u)", "v"), "clr"
        if m == "rmad":
            return em.new("L", f"l_rmad({s[0]}, {s[1]}, {s[2]})", "v"), "real"
        if m == "cmad":
            return em.new("L", f"l_cmad({s[0]}, {s[1]}, {s[2]})", "v"), "cplx"
        if m == "mads":
            return em.new("L", f"l_mads({s[0]}, {s[1]}, {s[2]})", "v"), "real"
        if m == "maf":
            if st.static["k_out"] == "cplx":
                raise Unsupported("maf on a result of cmad: its odd lanes are not known")
            return em.new("L", f"l_rmad({self.take(st, 'out', 'the result that maf feeds back')}, {s[1]}, {s[2]})", "v"), "real"
        acc, kind = self.take(st, "acc", "the accumulator"), self.known(st, "k_acc")
        if m == "rmac":
            if kind == "cplx":
                raise Unsupported("rmac on a result of cmad: its odd lanes are not known")
            return em.new("L", f"l_rmad({s[0]}, {s[1]}, {acc})", "v"), "real"
        return em.new("L", f"l_cmad({s[0]}, {s[1]}, {acc})", "v"), "cplx"

    def result_line(self, em, st, m):
        """wr -> [(register, C expression of its new value)]"""
        ptr = self.known(st, "rag_rV")[0]
        r, off = ptr // 64 % 8, ptr % 64
        prec, out = st.static["h6"], st.values.get("out")
        if (prec is None or prec[:2] == "~~" or out is None or unk(out) and out[0] == "!") and not self.creg(st, 15):
            # the first wr of a pipelined loop comes before its first result: the register is not known then, a use of it is a stop
            em.used.add("wr of what is not known")
            return [(r, None)]
        prec = self.known(st, "h6")
        x, kind = self.take(st, "out", "the result that wr writes"), self.known(st, "k_out")
        switches = self.creg(st, 15)
        if m == "wr.straight" and switches % 2:
            m = "wr.fft4"                        # one code: with the FFT switch on it writes butterflies
        em.used.add(f"{m} {prec} {kind}")
        if m.startswith("wr.fft"):
            return self.butterflies(em, st, int(m[6:]), prec, x, kind, r, off)
        if m == "wr.straight":
            if switches:
                raise Unsupported("wr.straight with a switch of control register 15 on")
            if kind == "cplx":
                raise Unsupported("wr.straight of a cmad result")
            return [(r, f"v_from_{prec}({x})")]
        if switches // 4:
            raise Unsupported("wr.hlinecplx with the results of the butterflies in one line")
        if kind == "clr":
            raise Unsupported("wr.hlinecplx behind clr.au")
        if prec == "single":
            return [(r, f"v_from_single(l_even({x}))")]
        return [(r, f"v_half_line({self.vreg(em, r)}, v_from_{prec}(l_even({x})), {off // 32})")]

    def butterflies(self, em, st, n, prec, x, kind, r, off):
        """wr.fft<n>: 32 elements into one register, or 16 each into the two registers of a pair"""
        switches = self.creg(st, 15)
        if not switches % 2:
            raise Unsupported(f"wr.fft{n} without the FFT switch")
        line = bool(switches // 4)
        if not line and n >= 2:
            raise Unsupported(f"wr.fft{n} with the results in two registers (no butterflies)")
        if kind != "cplx":
            raise Unsupported("wr.fft of a result that is not of cmad")
        em.used.add(f"wr.fft{n} {'line' if line else 'two'} {prec}")
        index = [2 * fft_word(line, n, j) for j in range(32)] + [0] * 32
        y = em.new("V", f"v_from_{prec}(l_order({x}, {self.table('uint32_t', index)}))", "f")[1]
        b = off // 2 if prec == "single" else off
        if line:
            return [(r, y if prec == "single" else f"v_half_line({self.vreg(em, r)}, {y}, {b // 32})")]
        out = []
        for k, reg in enumerate((r // 2 * 2, r // 2 * 2 + 1)):
            old = self.vreg(em, reg)
            if prec == "single":
                out.append((reg, f"v_half_line({old}, v_both({y}.{('lo', 'hi')[k]}), {b // 16})"))
            else:
                part = f"_mm512_extracti64x4_epi64({y}.lo, {k})"
                out.append((reg, f"v_quarter({old}, {part}, {b // 16})"))
        return out

    def rotation(self, em, st, m):
        """ror, rol -> [(register, C expression)]"""
        d = m[2]
        mode = self.known(st, "rot" if d == "r" else "rol")
        if mode not in ROTATIONS[d]:
            raise Unsupported(f"{m} {mode}")
        em.used.add(f"{m} {mode}")
        r, count, n = ROTATIONS[d][mode]

        def one(reg, other):
            x, y = self.vreg(em, reg), self.vreg(em, other)
            if d == "r":
                return f"v_rotate({x}, {y})" if n == 2 else f"v_rotr({x}, {y}, {n})"
            return f"v_rotl({x}, {y}, {n})"
        return [(reg, one(reg, reg ^ 1)) for reg in range(r, r + count)]

    # ── one bundle ──
    def bundle(self, em, st, ins):
        """-> cycles more than one"""
        s, v = st.static, st.values
        s["direct"], s["next"], self.incoming, self.junk = (), (), None, s["junk"]
        ops, scalars, sets, reads = {}, [], [], []
        for m, a in ins:
            vr = bool(a) and isinstance(a[0], str) and re.fullmatch(r"R[0-7]", a[0])
            kind = "au" if m in AU else "wr" if m in WR else "set" if m in SETS else "rd" if m == "rd" else None
            if m == "ld" and len(a) == 1:
                kind = "ldv"
            elif m == "st" and len(a) == 1:
                kind = "stv"
            elif m in LDR and len(a) == 1 and vr:
                kind = "ldr"
            elif m in THROUGH and a and a[0] == ("mem", "rV", 1, 0, False):
                kind = "through"
            elif m in ("ror", "rol", "st.w", "st.w.br", "mv.vraptr"):
                kind = m
            elif m == "mv" and vr:
                kind = "mvr"
            elif m == "clr" and vr:
                kind = "clr"
            if kind is None:
                scalars.append((m, a))
            elif kind == "set":
                if m in ("set.vraptr", "set.vraincr") and len(a) == 5:
                    sets += [(m, (p, x)) for p, x in zip(PORTS, a)]
                else:
                    sets.append((m, a))
            elif kind == "rd":
                reads.append(int(a[0][1]))
            elif kind in ops:
                raise Unsupported(f"two instructions of the kind of {m}")
            else:
                ops[kind] = (m, a)
        vector = bool(ops or reads or sets)
        if vector:
            for n in (4, 22):
                if self.creg(st, n):
                    raise Unsupported(f"an operation of the vector unit while control register {n} is not 0")
        if len(set(reads)) != len(reads):
            raise Unsupported("two reads of one port")
        if s["fftnew"] and (reads or "wr" in ops):
            raise Unsupported("rd or wr right behind set.creg 15")
        if self.creg(st, 15) and reads and any(m == "set.smode" for m, _ in sets):
            raise Unsupported("set.Smode beside rd with a switch of control register 15 on")
        names = [m for m, _ in ins]
        if "sth" in names and any(m in names for m in ("rmad", "rmac", "mads", "maf")) or "ldh.s" in names and "mads" in names:
            raise Unsupported("a half-word access beside an AU operation (chip and ISS differ)")
        if any(k in ops for k in ("stv", "st.w", "st.w.br")) and sum(k in ops for k in ("stv", "st.w", "st.w.br")) > 1:
            raise Unsupported("two stores through rSt in one bundle")

        # modes and precisions
        mode = [s["m0"], s["m1"], s["m2"]]
        newp = None
        for m, a in sets:
            port = m in ("set.vraptr", "set.vraincr", "set.vrarange1", "set.vrarange2", "set.br")
            if sum(x == m and (not port or b[0] == a[0]) for x, b in sets) > 1:
                raise Unsupported(f"{m} twice in one bundle")
            if m == "set.smode":
                mode = self.modes(mode, a)
            elif m == "set.prec":
                if any(x not in PREC for x in a) or len(a) != 5:
                    raise Unsupported(f"set.prec {a}")
                newp = a
        # sources, AU, writes into the vector registers: all from the state before the bundle
        fresh = {}
        for p in reads:
            try:
                fresh[p] = self.source(em, st, p, mode[p])
            except Junk as e:                                           # not known either: what the AU makes of it is not, and a use of that is a stop
                fresh[p] = f"!{e}"
        au = self.operation(em, st, ops["au"][0]) if "au" in ops else None
        writes = []                                                     # (register, expression)
        touched = {"rS%d" % p for p in reads}
        if "wr" in ops:
            writes += self.result_line(em, st, ops["wr"][0])
            touched.add("rV")
        if "ldr" in ops:
            writes += self.loaded(em, st, *ops["ldr"])
        if "through" in ops:
            writes.append(self.through(em, st, *ops["through"]))
            touched.add("rV")
        for k in ("ror", "rol"):
            if k in ops:
                if any(m == "set.rot" for m, _ in sets):
                    raise Unsupported(f"{k} beside set.rot")
                writes += self.rotation(em, st, k)
        if "clr" in ops:
            writes.append((int(ops["clr"][1][0][1]), "v_fill(0u)"))
        moved = None                                                    # mv R: read now, lands at the end of the next bundle
        if "mvr" in ops:
            a = ops["mvr"][1]
            if len(a) != 2 or not re.fullmatch(r"R[0-7]", str(a[1])):
                raise Unsupported(f"mv {a}")
            em.used.add("mv R,R")
            moved = (int(a[0][1]), em.new("V", self.vreg(em, int(a[1][1])), "mr"))
        if "clr" in ops:
            em.used.add("clr R")
        if s["mvr"] is not None:
            # what else writes the register now: the ISS lets some ops win and others lose
            # (another write of the same register beside it is one of the two writes that are refused below)
            writes.append((s["mvr"], v.pop("mvr")[1]))
            s["mvr"] = None
        if len({r % 8 for r, _ in writes}) != len(writes):
            raise Unsupported("two writes of one vector register in a bundle")
        s["junk"] = tuple(sorted(set(s["junk"]) - {r % 8 for r, e in writes if e} | {r % 8 for r, e in writes if not e}))
        new = [(r, em.new("V", e, "v")[1]) for r, e in writes if e]
        # memory: a load reads and a store takes its register before the bundle
        stores = []
        if "stv" in ops:
            stores.append(self.line_out(em, st, ops["stv"][1][0]))
            touched.add("rSt")
        for k in ("st.w", "st.w.br"):
            if k in ops:
                stores.append(self.word_out(em, st, k, ops[k][1]))
                touched.add("rSt")
        if "ldv" in ops:
            self.line_in(em, st, ops["ldv"][1][0])
        if "mv.vraptr" in ops:
            self.pointer_out(em, st, ops["mv.vraptr"][1])
        for m, a in scalars:
            self.scalar(em, st, m, a, stores)
        for m, a in sets:
            if m == "set.br":
                self.set_br(em, st, ops, *a)
        for r, x in new:
            em.do(f"{self.vreg(em, r, True)} = {x};")
        for line in stores:
            em.do(line)
        self.beside(ins, sets, ops)
        self.pointers(em, st, sets, touched)

        # the stages move on
        if moved:
            s["mvr"], v["mvr"] = moved
        for p in range(3):
            n, c = "s%dn" % p, "s%dc" % p
            if n in v:
                v[c] = v.pop(n)
            if p in fresh:
                v[n] = fresh[p]
            s["m%d" % p] = mode[p]
        chain = ("r1", "r2", "r3", "out")
        for a, b in ((2, 3), (1, 2), (0, 1)):
            if chain[a] in v:
                v[chain[b]] = v.pop(chain[a])
                s["k_" + chain[b]] = s["k_" + chain[a]]
            s["k_" + chain[a]] = None
        if au:
            v["r1"] = v["acc"] = au[0]
            s["k_r1"] = s["k_acc"] = au[1]
        for a, b, oa, ob in (("l2", "data", "o2", "odata"), ("l1", "l2", "o1", "o2")):
            if a in v:
                v[b] = v.pop(a)
                v.pop(ob, None)
                if oa in v:
                    v[ob] = v.pop(oa)
        if self.incoming:
            v["l1"], off = self.incoming
            if off:
                v["o1"] = off
        for i in (6, 5, 4, 3, 2):
            s["h%d" % i] = s["h%d" % (i - 1)]
        s["h1"] = s["pv"]
        if newp:
            for k, x in zip(("p0", "p1", "p2", "pa", "pv"), newp):
                s[k] = x
        s["fftnew"] = 0
        for k, x in s["next"]:
            s[k] = x
        s["next"], s["direct"] = (), ()
        return 0

    def modes(self, mode, a):
        mode, signs, named = list(mode), [], set()
        for x in a:
            if x in SIGNS:
                signs.append(x[2:])
                if x == "s0abs":
                    named.add(0)
                    mode[0] = ("straight", ())
            elif x in MODES:
                p, m = MODES[x]
                if p in named:
                    raise Unsupported(f"set.Smode {a}")
                named.add(p)
                mode[p] = (m, ())
            else:
                raise Unsupported(f"set.Smode {x}")
        if signs and 0 not in named:
            raise Unsupported("a sign of S0 without a mode of S0")
        if signs:
            if "conj" in signs and mode[0][0] == "group2nc":
                raise Unsupported("S0conj with S0group2nc (chip and ISS differ)")
            mode[0] = (mode[0][0], tuple(sorted(signs)))
        return mode

    def loaded(self, em, st, m, a):
        """ld.<mode> Rn: the data register into vector registers -> [(register, C expression)]"""
        r = int(a[0][1:])
        line = st.values.get("data")
        if m == "ld.r" and (line is None or unk(line) and line[0] == "!"):      # before the first load of a loop: see result_line
            em.used.add("ld.r of what is not known")
            return [(r, None)]
        line = self.take(st, "data", "the line in the data register")
        em.used.add(m)
        if m == "ld.r":
            return [(r, line)]
        two = m in ("ld.l2h_h2l", "ld.h2l_l2h")
        if two and r % 2:
            raise Unsupported(f"{m} with an odd register (the ISS stops)")
        off = self.take(st, "odata", "the offset of the line in the data register")
        # an odd offset, or an odd store at any time: chip and ISS differ
        self.stop(em, st, "E_REFUSED", unless=f"({off} & 1u) | S->oddst")
        k = f"({off} >> 1)"
        parts = m[3:].split("_") if two else [m[3:]]
        return [(r + j, f"v_{p}({self.vreg(em, r + j)}, {line}, {k})") for j, p in enumerate(parts)]

    def through(self, em, st, m, a):
        """fill.<w|h|d|q> and mv.<w|h|d|q> [rV], x"""
        ptr = self.known(st, "rag_rV")[0]
        if len(a) != 2:
            raise Unsupported(f"{m} {a}")
        r, off = ptr // 64 % 8, ptr % 64
        op, width = m.split(".")
        regs = a[1] if isinstance(a[1], tuple) else (a[1],)
        if len(regs) != {"w": 1, "h": 1, "d": 2, "q": 4}[width] or len(regs) > 1 and not all(isinstance(x, str) for x in regs):
            raise Unsupported(f"{m} {a}")
        if op == "fill" and not all(isinstance(y, str) for y in regs):
            raise Unsupported(f"{m} with an immediate")
        x = [self.value(em, y) for y in regs]
        em.used.add(m)
        if width == "h":
            x = [f"({x[0]} & 0xFFFFu)"]
        if op == "fill":
            if width == "h":
                x = [f"{x[0]} * 0x10001u"]
            words = (x * 4)[:4] if len(x) != 4 else x
            return r, f"v_fill4({', '.join(words)})"
        half_words = {"w": 2, "h": 1, "d": 4, "q": 8}[width]
        if off % half_words:
            raise Unsupported(f"{m} [rV] at a pointer that is not a multiple of {half_words} half-words")
        old = self.vreg(em, r)
        if width == "h":
            return r, f"v_put_hword({old}, {off}, {x[0]})"
        e = old
        for j, y in enumerate(x):
            e = f"v_put_word({e}, {off // 2 + j}, {y})"
        return r, e

    def line_in(self, em, st, m):
        h = self.half_address(em, m) if self.split else None
        ad = self.address(em, st, m, 128)
        em.vector = True
        em.used.add("ld line" + (" step" if m[4] else ""))
        x = em.new("V", f"v_load(mem + {ad})", "l")
        if self.incoming:
            raise Unsupported("two loads into the data register in one bundle")
        # the offset is the address before the bundle, modulo a line (its register steps at the end of the bundle)
        self.incoming = (x, em.new("uint32_t", f"{h} & 63u", "o") if h else None)

    def line_out(self, em, st, m):
        r = self.known(st, "rag_rSt")[0] % 8
        em.vector = True
        em.used.add("st line" + (" step" if m[4] else ""))
        if self.split:
            self.note_store(em, self.half_address(em, m))
        ad = self.address(em, st, m, 128)
        x = em.new("V", self.vreg(em, r), "x")[1]
        return f"v_store(mem + {ad}, {x});"

    def word_out(self, em, st, m, a):
        """st.w and st.w.br: element 0 of R[rSt]"""
        r = self.known(st, "rag_rSt")[0] % 8
        if len(a) != 1:
            raise Unsupported(f"{m} {a}")
        x = em.new("uint32_t", f"v_word({self.vreg(em, r)}, 0)", "x")[1]
        em.used.add(m + (" step" if a[0][4] else ""))
        if m == "st.w":
            h = self.half_address(em, a[0])
            self.stop(em, st, "E_REFUSED", unless=f"{h} & 1u")
            self.note_store(em, h)
            ad = self.address(em, st, a[0], 4)
        else:
            _, base, sign, i, post = a[0]
            code = st.static.get("br_" + base)
            if code is None or not post and i != 0:
                raise Unsupported(f"st.w.br through {base} without set.br")
            b = self.lvalue(em, base)
            h = st.values["rev_" + base][1]
            self.stop(em, st, "E_REFUSED", unless=f"{h} & 1u")
            self.note_store(em, h)
            ad = em.new("uint32_t", f"({h} & {ADDRESS & ~1}u) * 2u", "ad")[1]
            self.checked(em, ad, 4)
            st.values["rev_" + base] = em.new("uint32_t", f"s_brev({b}, {5 + code})", "br")
            if post:
                off = f"{sign * i & 0xFFFFFFFF}u" if isinstance(i, int) else f"{'-' if sign < 0 else ''}1u * {self.lvalue(em, i)}"
                self.direct(em, st, base, f"({b} + {off}) & {ADDRESS}u")
        return f"wr32(mem + {ad}, {x});"

    def set_br(self, em, st, ops, base, code):
        if not (isinstance(base, str) and base[0] == "a" and is_reg(base)) or not 0 <= code < 11:
            raise Unsupported(f"set.br {base}, {code}")
        if "st.w.br" in ops and ops["st.w.br"][1][0][1] == base:
            raise Unsupported("set.br beside st.w.br of the same register")
        em.used.add(f"set.br {code}")
        st.static["br_" + base] = code
        st.values["rev_" + base] = em.new("uint32_t", f"s_brev({self.lvalue(em, base)}, {5 + code})", "br")

    def pointer_out(self, em, st, a):
        """mvB.VRAptr x, rP: the pointer from before the bundle into a scalar register"""
        if len(a) != 2 or not (is_reg(a[0]) and a[0][0] == "g") or a[1] not in PORTS:
            raise Unsupported(f"mv.VRAptr {a}: a pointer from a register is not known at translation time")
        p = self.known(st, "rag_" + a[1])[0]
        em.used.add("mvB.VRAptr " + a[1])
        self.direct(em, st, a[0], f"{p}u")

    def beside(self, ins, sets, ops):
        """pairs in one bundle in which chip and ISS differ, or the ISS stops"""
        through = "through" in ops
        ptr = [a for m, a in sets if m == "set.vraptr"]
        inc = [a for m, a in sets if m == "set.vraincr"]
        if through and any(a[0] != "rV" for a in ptr) or through and any(a[0] == "rV" for a in inc):
            raise Unsupported("a write through rV beside set.VRAptr of another port or set.VRAincr rV (chip and ISS differ)")
        if inc and any(m == "clr.vra" for m, _ in sets):
            raise Unsupported("set.VRAincr beside clr.VRA (chip and ISS differ)")
        if any(256 <= a[1] < 384 for a in ptr + inc) and any(m == "mv" and a[1] in ("g6", "g7", "a10", "a11") for m, a in ins):
            raise Unsupported("mv from g6, g7, a10 or a11 beside a pointer set to 256..383 (chip and ISS differ)")
        if through and "ldr" in ops:
            raise Unsupported("a write through rV beside ld.<mode>")

    def pointers(self, em, st, sets, touched):
        """post-update of the pointers in use, then clr.VRA, then the settings"""
        s = st.static
        for p in sorted(touched):
            ptr, inc, a1, w1, a2, w2 = self.known(st, "rag_" + p)
            if not (a1 or w1) and (a2 or w2):
                raise Unsupported("a step with range 2 set and range 1 not (the ISS stops)")
            nxt = (ptr + inc) % (1 << BITS[p])
            if a1 or w1:
                if ptr == w1:
                    nxt = a2 if a2 or w2 else a1
                elif (a2 or w2) and ptr == w2:
                    nxt = a1
                em.used.add("range " + ("2" if a2 or w2 else "1"))
            s["rag_" + p] = (nxt, inc, a1, w1, a2, w2)
        for m, a in sets:
            if m not in ("set.smode", "set.prec", "set.br"):
                em.used.add(m)
            if m == "clr.vra":
                for p in PORTS:
                    s["rag_" + p] = (0,) * 6
        for m, a in sets:
            if m == "set.rot":
                # one operand sets the mode of ror or of rol, two set both
                for x in a:
                    d = [d for d in ("r", "l") if x in ROTATIONS[d]]
                    if not d or len(a) > 2:
                        raise Unsupported(f"set.rot {a}")
                    s["rot" if d[0] == "r" else "rol"] = x
            if m not in ("set.vraptr", "set.vraincr", "set.vrarange1", "set.vrarange2"):
                continue
            r = list(self.known(st, "rag_" + a[0]))
            if m == "set.vraptr":
                r[0] = a[1] % (1 << BITS[a[0]])
            elif m == "set.vraincr":
                r[1] = a[1]
            else:
                r[2 if m == "set.vrarange1" else 4:4 if m == "set.vrarange1" else 6] = a[1:]
            s["rag_" + a[0]] = tuple(r)


# control registers whose effect is known here, with the values that were compared
CREGS = {4: (0,), 15: tuple(range(16)), 22: (0, 1), 24: tuple(range(7))}


@rule("set.creg")
def control_register(cpu, em, st, i, stores):
    n, v = i.a
    if n not in CREGS or v not in CREGS[n]:
        i.refuse("a control register or value without a rule")
    em.used.add(f"set.creg {n} {v:#x}")
    c = dict(st.static["creg"])
    if n == 15:                                 # it holds the two switches, as bits 0 and 2
        if st.static["br"]:
            i.refuse("set.creg 15 in the delay slots of a jump")
        v = fft_set(c.get(15, 0), v)
        st.static["next"] += (("fftnew", 1),)
    c[n] = v
    st.static["next"] += (("creg", tuple(sorted(c.items()))),)              # from the next bundle on
