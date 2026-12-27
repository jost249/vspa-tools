# SPDX-License-Identifier: Apache-2.0
"""The words of a linked VSPA2 program -> bundles of instructions, with our own tables (encoding/vspa2_insns.json) and no other tool.

    python3 -I decode.py PROGRAM [--table vspa2_insns.json]     # every word that is not known, and the counts

The tables say which code an assembler text gets; here they are read backwards. A word is accepted only if every bit of it is accounted
for: the format, each slot, and in a slot one form whose fixed bits, registers and constants together give exactly this code. What does not
match completely is `Unknown`, never a guess.

An instruction is (mnemonic, operands). Mnemonics are in lower case and without the letter of the slot (`ldS`, `setA.VRAptr` and `ld`,
`set.VRAptr` are the same operation in another place); the letter is dropped only where `SLOT_LETTER` lists the name. Operands: int, a register
name, a key word, or ("mem", base, sign, index, post): `[base + sign index]` with post False, `[base] + sign index` with post True."""
import json
import os
import re
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FAMILY_LO = {"A": 24, "B": 43, "C": 24, "D": 2, "V": 2, "Z": 0, "X": 60}
WIDTH = {"A": 19, "B": 17, "C": 36, "S": 29, "D": 58, "V": 22, "Z": 2, "X": 1}
FORMATS = {0b011: "BA", 0b010: "C", 0b001: "S", 0b000: "D"}     # bits 63:61 -> the slots beside V, Z and X (format 0 has no V)
# the parts of the vector slot: arithmetic, scalar unit of the AU, write, load of a register, rotation, the three source reads
V_PARTS = (0xF, 0x70, 0x380, 0x1FC00, 0x60000, 0x80000, 0x100000, 0x200000)
# names whose last letter only says in which slot the operation is
SLOT_LETTER = ("ld", "st", "ldh", "sth", "add", "sub", "mv", "cmp", "and", "set", "rsub", "nop")


class Unknown(Exception):
    pass


def base_name(m):
    """`ldS` -> ld, `setA.vraptr` -> set.vraptr, `ldhS.s` -> ldh.s; `mvS.z` -> mv.z"""
    head, dot, rest = m.lower().partition(".")
    if len(head) > 1 and head[:-1] in SLOT_LETTER and head[-1] in "abcds" and head not in SLOT_LETTER:
        head = head[:-1]
    return head + dot + rest


class Form:
    """one spelling of one encoding"""
    def __init__(self, f):
        self.family, self.fixed, self.rep = f["family"], f["fixed"], f["rep"]
        self.mnemonic = base_name(f["mnemonic"])
        self.sig, self.skeleton, self.combos = f["sig"], f["skeleton"], f.get("combos")
        self.fields, free = [], 0
        kinds = [k for k in self.sig.split(".") if k != "p"] if self.sig else []
        self.holes = len(kinds)
        for d in f["fields"]:
            if d["kind"] == "reglist":                                  # one operand that is any set of registers
                free |= d["mask"]
                self.fields.append(("reglist", d["holes"][0], d["mask"], {b: r for r, b in d["bits"].items()}))
            elif d["kind"] == "regset":
                free |= d["mask"]
                self.fields.append(("regset", d["holes"], d["mask"], {b: r for r, b in d["bits"].items()}))
            elif d["kind"] in ("reg", "id"):
                inv, mask = {}, 0
                for name, code in sorted(d["table"].items(), key=lambda e: "fft" in e[0]):
                    mask |= code                                        # s0word before s0fft2, the same code
                    inv.setdefault(code, []).append(name)
                mask |= d["mask"]
                free |= mask
                self.fields.append((d["kind"], d["hole"], mask, inv))
            else:
                pos = d.get("pos")
                if pos is None:
                    if any(d["bitmasks"]):
                        raise ValueError(f"field without positions in {self.rep}")
                    self.fields.append(("label", d["hole"], 0, None))    # an operand without bits: only its label's relocation
                    continue
                mask = sum(1 << p for p in pos)
                free |= mask
                self.fields.append(("num", d["hole"], mask, d))
        self.free = free

    def match(self, code):
        """-> list of operand values by hole, or None"""
        vals = [None] * self.holes
        back = self.fixed
        for kind, hole, mask, x in self.fields:
            bits = code & mask
            if kind == "label":
                return None                                             # a spelling with labels: the one with a number stands beside it
            if kind == "reglist":
                regs = [r for b, r in sorted(x.items()) if bits & b]
                if not regs:
                    return None
                vals[hole] = regs
                back |= bits
            elif kind == "regset":
                regs = [r for b, r in sorted(x.items()) if bits & b]
                if len(regs) != len(hole):
                    return None
                for h, r in zip(hole, regs):
                    vals[h] = r
                back |= bits
            elif kind in ("reg", "id"):
                # bits that are fixed in this form and lie in the field's mask belong to the fixed part
                names = x.get(bits & ~self.fixed) or x.get(bits)
                if names is None:
                    return None
                if vals[hole] is not None and vals[hole] != names[0]:
                    return None                                         # one operand in two fields
                vals[hole] = names[0]
                back |= bits
            else:
                u = 0
                for i, p in enumerate(x["pos"]):
                    u |= ((code ^ x["zero"]) >> p & 1) << i
                v = number(x, u)
                if v is None:
                    return None
                vals[hole] = v
                back |= bits
        if back != code or None in vals:
            return None
        if self.combos:
            sub = [subclass(str(vals[h])) for h in self.combos["holes"]]
            if sub not in self.combos["allowed"]:
                return None
        return vals


def number(x, u):
    """the constant whose field holds u: the value in the form's range that is written as u, or None. Where there are two (the words and
    halves of 32 and 16 bits and the increment of rSt, which counts modulo 8), the lower one, which is the signed number"""
    size, out = 1 << x["width"], []
    if x["xform"] == "log2":
        v = 1 << (u + x["offset"] << x["step"])
        return v if x["min"] <= v <= x["max"] else None
    lo = -(-x["min"] >> x["step"]) - x["offset"]
    v = lo + (u - lo) % size                                            # the smallest value from min on
    while (v + x["offset"]) << x["step"] <= x["max"]:
        out.append((v + x["offset"]) << x["step"])
        v += size
    if len(out) > 2:
        raise ValueError("a field with several values")
    return out[0] if out else None


def subclass(r):
    if r in ("sp", "rS0", "rS1", "rS2", "rV", "rSt"):
        return "sp" if r == "sp" else "r"
    m = re.fullmatch(r"([agRS])\d+", r)
    return m.group(1) if m else r


class Decoder:
    def __init__(self, table=None):
        table = table or next(p for p in (os.path.join(HERE, "vspa2_insns.json"), os.path.join(HERE, "..", "encoding", "vspa2_insns.json"))
                              if os.path.exists(p))
        more = os.path.join(HERE, "more_insns.json")                    # forms without an example in encoding/
        d = json.load(open(table)) + (json.load(open(more)) if os.path.exists(more) else [])
        self.forms, self.cache = {}, {}
        for f in d:
            self.forms.setdefault(f["family"], []).append(Form(f))

    def spellings(self, family, code):
        """all instructions that have this code in this slot, without repeats"""
        k = (family, code)
        if k not in self.cache:
            out = []
            for f in self.forms.get(family, []):
                v = f.match(code)
                if v is not None:
                    i = (f.mnemonic, operands(f, v))
                    if i not in out:
                        out.append(i)
            self.cache[k] = out
        return self.cache[k]

    def one(self, family, code):
        s = self.spellings(family, code)
        if not s:
            raise Unknown(f"{family} {code:#x}")
        return choose(s, f"{family} {code:#x}")

    def vector(self, code):
        out = []
        for part in V_PARTS:
            c = code & part
            if c:
                out.append(self.one("V", c))
        return out

    def word(self, w):
        """-> the bundles of a word (one or two), each a list of instructions"""
        if w >> 63:
            if w >> 60 & 7:
                raise Unknown("bits 62:60 of a word of scalar halves")
            lo, hi = w >> 2 & (1 << 29) - 1, w >> 31 & (1 << 29) - 1
            z = self.marks(w)
            first = [self.one("S", lo)] + z
            if not hi:
                return [first]
            if z:
                raise Unknown("marks in a word of two bundles")
            return [first, [self.one("S", hi)]]
        fmt = FORMATS[w >> 61 & 3]
        out, seen = [], w >> 61 << 61
        for fam in fmt:
            lo = 31 if fam == "S" else FAMILY_LO[fam]
            c = w >> lo & (1 << WIDTH[fam]) - 1
            seen |= c << lo
            if c:
                out.append(self.one(fam, c))
        if fmt != "D":
            v = w >> 2 & (1 << 22) - 1
            seen |= v << 2
            out += self.vector(v)
        out += self.marks(w)
        seen |= w & 3 | w & 1 << 60
        if seen != w:
            raise Unknown(f"bits {w ^ seen:#x} outside of the slots")
        return [out]

    def marks(self, w):
        if w & 3 == 3:
            raise Unknown("both marks of the last slot")                # with a jump this is another operation (loop_break)
        out = [self.one("Z", w & 3)] if w & 3 else []
        if w >> 60 & 1 and not w >> 63:
            out.append(self.one("X", 1))
        return out


def canonical(m, a):
    """one name for the spellings that have the same code. Each line is a statement of the assembler, which gives one code for both"""
    head, *rest = m.split(".")
    if rest and rest[-1] in ("al", "hs", "lo"):                         # `.al`: always
        m = ".".join([head] + rest[:-1] + {"al": [], "hs": ["cc"], "lo": ["cs"]}[rest[-1]])
        head, *rest = m.split(".")
    if head in ("add", "sub", "cmp", "mv", "rsub") and rest in (["s"], ["z"]):
        m = head                                                        # how the constant was widened; the operand is the wide one
    if m in ("add.laddr", "ld.laddr", "st.laddr"):                      # steps in lines of 64 half-words
        m = head
        a = tuple(x[:3] + (64 * x[3],) + x[4:] if isinstance(x, tuple) and isinstance(x[3], int) else 64 * x if isinstance(x, int) else x
                  for x in a)
    if m == "ld" and len(a) == 1 and str(a[0]).startswith("R"):
        m = "ld.r"
    if m in ("div", "mod") and len(a) == 2 and a[1] > 32767:            # the constants above 32767 are the unsigned ones
        m += ".z"
    if m == "mv.w" and len(a) == 3:                                     # low half, high half
        a = (a[0], ((a[1] & 0xFFFF) | (a[2] & 0xFFFF) << 16) - ((a[2] & 0x8000) << 17))
    return SAME.get(m, m), a


SAME = {"ld.normal": "ld.r", "wr.fftn": "wr.fft1", "wr.even": "wr.fft3", "wr.fft5": "wr.fn", "wr.fft4": "wr.straight", "nops": "nop"}


def choose(s, where):
    """the one instruction behind several spellings of a code"""
    c = []
    for m, a in s:
        i = canonical(m, a)
        if i not in c:
            c.append(i)
    if len(c) == 2 and c[0][0] == c[1][0]:                              # `add g0, 5` beside `add g0, g0, 5`: one code, the long form
        c.sort(key=lambda i: len(i[1]))
        x, y = c[0][1], c[1][1]
        if len(y) == len(x) + 1 == 3 and y == (x[0],) + x:
            return c[1]
    if len(c) == 1:
        return c[0]
    raise Unknown(f"{where}: {c}")


def operands(f, v):
    """the lexemes of a form with their values -> operands"""
    toks, h, sk = [], 0, 0
    s = f.skeleton
    # the skeleton has one sign per lexeme: # number, % register, @ word, other characters stand for themselves
    for ch in s:
        if ch in "#%@":
            toks.append(v[h])
            h += 1
        else:
            toks.append(("p", ch))
    out, cur, i = [], [], 0
    groups = [[]]
    depth = 0
    for t in toks:
        if t == ("p", "["):
            depth += 1
        if t == ("p", "]"):
            depth -= 1
        if t == ("p", ",") and not depth:
            groups.append([])
        else:
            groups[-1].append(t)
    for g in groups:
        if not g:
            continue
        if ("p", "[") in g:
            a, b = g.index(("p", "[")), g.index(("p", "]"))
            inner, post = g[a + 1:b], g[b + 1:]
            base, rest = inner[0], inner[1:]
            if post and rest:
                raise Unknown("an address with both an offset and a step")
            sign, idx = step(rest or post)
            if isinstance(idx, int):
                sign, idx = 1, sign * idx
            out.append(("mem", base, sign, idx, bool(post) and (idx != 0 or base != "sp")))  # a step by 0 still cuts the base; sp is cut already
        elif ("p", ":") in g:
            regs = tuple(x for x in g if x != ("p", ":"))               # g0:g1; `jmp 1:` is a number with a colon
            out.append(regs[0] if len(regs) == 1 else regs)
        elif len(g) == 1 and isinstance(g[0], list):
            out += g[0]                                                 # a list of registers
        elif len(g) == 1:
            out.append(g[0])
        else:
            raise Unknown(f"operand {g} of {f.rep}")
    return tuple(out)


def step(t):
    if not t:
        return 1, 0
    sign = 1
    if isinstance(t[0], tuple):
        sign = -1 if t[0][1] == "-" else 1
        t = t[1:]
    if len(t) != 1:
        raise Unknown(f"address {t}")
    return sign, t[0]


# ── the linked file ──
def read_elf(path):
    """-> (entry, [(name, address, flags, bytes)] of the loaded sections, {symbol: address}). A global symbol counts before a local one of the same name"""
    d = open(path, "rb").read()
    if d[:6] != b"\x7fELF\x01\x01":
        raise ValueError(f"{path}: not a 32-bit little-endian ELF file")
    entry, _ph, shoff = struct.unpack_from("<3I", d, 24)
    es, n, sx = struct.unpack_from("<3H", d, 46)
    sh = [struct.unpack_from("<10I", d, shoff + i * es) for i in range(n)]
    name = lambda tab, off: d[sh[tab][4] + off:d.index(b"\0", sh[tab][4] + off)].decode()
    secs, syms, local = [], {}, {}
    for s in sh:
        if s[2] & 2 and s[5]:
            secs.append((name(sx, s[0]), s[3], s[2], bytes(s[5]) if s[1] == 8 else d[s[4]:s[4] + s[5]]))
        if s[1] == 2:
            for j in range(0, s[5], 16):
                nm, val, _sz, info, _o, shn = struct.unpack_from("<IIIBBH", d, s[4] + j)
                if nm and shn and info & 15 != 4:
                    (syms if info >> 4 else local).setdefault(name(s[6], nm), val)
    return entry, secs, {**local, **syms}


IPPU = 0x20000000


def code_words(path):
    """[(address, word)] of the core's code; IPPU sections are left out"""
    out = []
    for nm, addr, fl, b in read_elf(path)[1]:
        if fl & 4 and not fl & IPPU:
            out += [(addr + i, int.from_bytes(b[i:i + 8], "little")) for i in range(0, len(b) - 7, 8)]
    return out


def main(argv):
    table = None
    if "--table" in argv:
        i = argv.index("--table")
        table = argv[i + 1]
        del argv[i:i + 2]
    dec, bad = Decoder(table), 0
    for path in argv:
        ws = code_words(path)
        for a, w in ws:
            try:
                dec.word(w)
            except Unknown as e:
                bad += 1
                print(f"{path} {a:#x} {w:016x}: {e}")
        print(f"{path}: {len(ws)} words")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
