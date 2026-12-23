"""Own VSPA2 assembler (subset): preprocessed .sx/.sl text -> section bytes, bit-identical to vspa2-as.

    python3 -I encoding/asm.py in.sl [-o out.bin] [--section .text]

Pipeline: gas-like front end (macros, .if/.rept, .set, labels, sections, data directives) ->
bundles of micro-ops -> per micro-op candidate encodings from vspa2_insns.json (encode.Encoder) ->
family assignment and bundle format -> halfword (HW) pairing of scalar-only bundles -> 64-bit words.

Symbol operands are emitted as 0 with a relocation record (vspa2-as does the same, it never resolves
them in the object), except set.loop start/end labels, whose word distance is encoded here.
IPPU code (.ippu ... .vcpu) is encoded with ippu.Encoder (ippu_insns.json), one 32-bit word per bundle.
Not covered: ELF writing (see docs/ENCODING.md)."""
from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import encode  # noqa: E402
import lex  # noqa: E402

# ------------------------------------------------------------------------------------------------
# word layout (docs/ENCODING.md §1)
FMT_BITS = {"F1": 0b011, "F2": 0b010, "F3": 0b001, "F4": 0b000}
FAMILY_LO = {"A": 24, "B": 43, "C": 24, "D": 2, "V": 2, "Z": 0, "X": 60}
FORMAT_FAMILIES = {"F1": {"A", "B", "V", "Z", "X"}, "F2": {"C", "V", "Z", "X"},
                   "F3": {"S", "V", "Z", "X"}, "F4": {"D", "Z", "X"}}
PRIORITY = ["B", "A", "S", "C", "D", "V", "Z", "X"]     # vspa2-as family preference (observed)
S_HI, S_LO = 31, 2


class AsmError(Exception):
    pass


@dataclass
class Bundle:
    ops: list[str]
    labels: list[str]
    line: int
    word: int | None = None         # encoded word (filled later)
    fam: dict = field(default_factory=dict)
    s_code: int | None = None       # S-only bundles: 29-bit OpS code
    zx: int = 0                      # OpZ/OpX bits of an S-only bundle
    pairable: bool = False
    relocs: list = field(default_factory=list)


@dataclass
class Data:
    data: bytes
    labels: list[str]
    line: int


@dataclass
class Barrier:
    """A cpp line marker ('# N "file"'): vspa2-as never packs two bundles across it."""
    line: int


@dataclass
class IppuBundle:
    """One IPPU bundle (between .ippu and .vcpu): a single 32-bit word, the OR of its ops."""
    ops: list[str]
    labels: list[str]
    line: int
    syms: dict


@dataclass
class Align:
    n: int
    labels: list[str]
    line: int


class Section:
    def __init__(self, name):
        self.name = name
        self.items: list = []


# ------------------------------------------------------------------------------------------------
# front end

LABEL = re.compile(r"^\s*([A-Za-z_.$][\w.$]*)\s*:(?!:)")


def strip_comment(ln: str) -> str:
    out = []
    for i, ch in enumerate(ln):
        if ch == "#" or ln.startswith("//", i):
            break
        out.append(ch)
    return "".join(out)


class Front:
    """gas-like statement expansion: macros (params, vararg, defaults), .if/.elseif/.else/.endif,
    .ifb/.ifnb, .rept/.endr, .set/.equ; emits (line, labels, text) statements to the back end."""

    def __init__(self, back):
        self.back = back
        self.macros: dict[str, tuple[list, list[str]]] = {}
        self.syms: dict[str, int] = {}

    def eval(self, expr: str) -> int:
        lx = lex.lex(expr, self.syms)
        if len(lx) != 1 or lx[0][0] != "num":
            raise AsmError(f"cannot evaluate {expr!r}")
        return lx[0][1]

    def run(self, lines: list[tuple[int, str]]):
        i = 0
        cond: list[list[bool]] = []      # stack of [active, taken]
        while i < len(lines):
            no, raw = lines[i]
            i += 1
            if raw.lstrip().startswith("#"):
                if re.match(r"\s*#\s*\d+", raw) and all(c[0] for c in cond):
                    self.back.barrier(no)
                continue
            ln = strip_comment(raw).rstrip()
            s = ln.strip()
            low = s.lower()
            word = low.split(None, 1)[0] if low else ""
            # vspa2-as never packs two bundles across a directive statement (observed: .set, .if,
            # .else, .endif, .rept, .macro, .global, .align, ...), except .endr/.endm
            if word.startswith(".") and word not in (".endr", ".endm") and \
                    (all(c[0] for c in cond) or word in (".else", ".elseif", ".endif")):
                self.back.barrier(no)
            # conditionals are always tracked
            if word in (".if", ".ifb", ".ifnb", ".ifdef", ".ifndef"):
                parent = all(c[0] for c in cond)
                v = False
                if parent:
                    arg = s.split(None, 1)[1] if len(s.split(None, 1)) > 1 else ""
                    if word == ".if":
                        v = self.eval(arg) != 0
                    elif word == ".ifb":
                        v = not arg.strip()
                    elif word == ".ifnb":
                        v = bool(arg.strip())
                    elif word == ".ifdef":
                        v = arg.strip() in self.syms
                    else:
                        v = arg.strip() not in self.syms
                cond.append([parent and v, parent and v])
                continue
            if word == ".elseif":
                parent = all(c[0] for c in cond[:-1])
                if parent and not cond[-1][1]:
                    v = self.eval(s.split(None, 1)[1]) != 0
                    cond[-1] = [v, v]
                else:
                    cond[-1][0] = False
                continue
            if word == ".else":
                parent = all(c[0] for c in cond[:-1])
                cond[-1][0] = parent and not cond[-1][1]
                cond[-1][1] = True
                continue
            if word == ".endif":
                cond.pop()
                continue
            if not all(c[0] for c in cond):
                if word == ".macro":        # skip a whole definition inside a false branch
                    i = self._skip_block(lines, i, ".macro", ".endm")
                continue
            if word == ".macro":
                parts = s.split(None, 2)
                name = parts[1].rstrip(",")
                params = []
                rest = parts[2] if len(parts) > 2 else ""
                for p in [x.strip() for x in re.split(r"[,\s]+", rest) if x.strip()]:
                    m = re.fullmatch(r"(\w+)(?::(vararg|req))?(?:=(.*))?", p)
                    params.append((m.group(1), m.group(2), m.group(3)))
                j = self._skip_block(lines, i, ".macro", ".endm")
                self.macros[name.lower()] = (params, [t for _n, t in lines[i:j - 1]])
                i = j
                continue
            if word == ".rept":
                n = self.eval(s.split(None, 1)[1])
                j = self._skip_block(lines, i, ".rept", ".endr")
                body = lines[i:j - 1]
                for _ in range(n):
                    self.run(body)
                i = j
                continue
            if word in (".set", ".equ"):
                name, expr = s.split(None, 1)[1].split(",", 1)
                self.syms[name.strip()] = self.eval(expr)
                continue
            # labels
            labels = []
            while True:
                m = LABEL.match(ln)
                if not m:
                    break
                labels.append(m.group(1))
                ln = ln[m.end():]
            s = ln.strip()
            if not s:
                if labels:
                    self.back.label(no, labels)
                continue
            head = s.split(None, 1)[0].rstrip(";")
            if head.lower() in self.macros:
                self.back.label(no, labels) if labels else None
                arg = s[len(head):].strip()
                self.run([(no, t) for t in self._expand(head.lower(), arg)])
                continue
            self.back.statement(no, labels, s, self.syms)

    @staticmethod
    def _skip_block(lines, i, open_, close):
        depth = 1
        while i < len(lines):
            w = strip_comment(lines[i][1]).strip().lower().split(None, 1)
            i += 1
            if w and w[0] == open_:
                depth += 1
            elif w and w[0] == close:
                depth -= 1
                if depth == 0:
                    return i
        raise AsmError(f"unterminated {open_}")

    def _expand(self, name, arg):
        params, body = self.macros[name]
        arg = arg.rstrip(";").strip() if not any(p[1] == "vararg" for p in params) else arg
        vals = {}
        rest = arg
        for k, (pn, kind, default) in enumerate(params):
            if kind == "vararg":
                vals[pn] = rest.strip()
                rest = ""
                break
            if "," in rest:
                v, rest = rest.split(",", 1)
            else:
                v, rest = rest, ""
            v = v.strip()
            vals[pn] = v if v else (default or "")
        out = []
        for t in body:
            for pn in sorted(vals, key=len, reverse=True):
                t = t.replace("\\" + pn, vals[pn])
            t = t.replace("\\()", "")
            out.append(t)
        return out


# ------------------------------------------------------------------------------------------------
# back end


class Assembler:
    def __init__(self, enc: encode.Encoder):
        self.enc = enc
        self.sections: dict[str, Section] = {}
        self.cur = self._sec(".text")
        self.pending_labels: list[str] = []
        self.unsupported: list[tuple[int, str]] = []
        self.ippu = False
        self.ippu_bundles: list[list[str]] = []
        self._ippu_enc = None

    def ippu_word(self, b) -> int:
        if self._ippu_enc is None:
            import ippu
            self._ippu_enc = ippu.Encoder.load() if ippu.OUT.exists() else False
        if not self._ippu_enc:
            self.unsupported.append((b.line, "IPPU (no ippu_insns.json): " + "; ".join(b.ops)))
            return 0, 0
        return self._ippu_enc.bundle(b.ops, b.syms)

    def _sec(self, name):
        if name not in self.sections:
            self.sections[name] = Section(name)
        return self.sections[name]

    # -- statements ---------------------------------------------------------------------------
    def barrier(self, line):
        self.cur.items.append(Barrier(line))

    def label(self, line, labels):
        self.pending_labels += labels

    def _take_labels(self, labels):
        ls = self.pending_labels + labels
        self.pending_labels = []
        return ls

    def statement(self, line, labels, s, syms):
        low = s.lower()
        if low.startswith("."):
            d, arg = (s.split(None, 1) + [""])[:2]   # any white space ends the name (`.globl\t_f`)
            d = d.lower().rstrip(",")
            arg = arg.strip()
            if d == ".section":
                self.cur = self._sec(arg.split(",")[0].strip())
                self.pending_labels += labels
            elif d in (".text", ".data", ".bss"):
                self.cur = self._sec(d)
                self.pending_labels += labels
            elif d == ".ippu":
                self.ippu = True
            elif d == ".vcpu":
                self.ippu = False
            elif d in (".word", ".long", ".int", ".quad", ".short", ".hword", ".byte"):
                size = {".quad": 8, ".short": 2, ".hword": 2, ".byte": 1}.get(d, 4)
                out = b""
                for e in split_top(arg):
                    v = Front.eval_static(e, syms)
                    out += (v & ((1 << (8 * size)) - 1)).to_bytes(size, "little")
                self.cur.items.append(Data(out, self._take_labels(labels), line))
            elif d in (".align", ".balign", ".p2align"):
                n = Front.eval_static(arg.split(",")[0], syms)
                if d == ".p2align":
                    n = 1 << n
                self.cur.items.append(Align(n, self._take_labels(labels), line))
            elif d in (".global", ".globl", ".type", ".size", ".file", ".ident", ".local", ".weak",
                       ".icomm", ".comm", ".lcomm", ".extern"):
                self.pending_labels += labels
            else:
                self.unsupported.append((line, s))
            return
        ops = [o.strip() for o in s.split(";") if o.strip()]
        if not ops:
            return
        if self.ippu:
            self.cur.items.append(IppuBundle(ops, self._take_labels(labels), line, dict(syms)))
            self.ippu_bundles.append(ops)
            return
        self.cur.items.append(Bundle(ops, self._take_labels(labels), line))
        self.cur.items[-1].syms = dict(syms)

    # -- encoding -----------------------------------------------------------------------------
    def candidates(self, op, syms):
        return self.enc.candidates(op, syms)

    def bundle_options(self, b: Bundle):
        """Per op: ordered candidate list [(family, code, form)]; 'nop' handled by the caller."""
        out = []
        for op in b.ops:
            cs = self.candidates(op, b.syms)
            if not cs:
                raise AsmError(f"line {b.line}: no encoding for {op!r}")
            sh = sym_holes(op, b.syms)
            # a relocated operand takes the widest field (its value is unknown to the assembler)
            cs.sort(key=lambda c: (-sym_width(c[2], sh) if sh else 0,
                                   PRIORITY.index(c[0]) if c[0] in PRIORITY else 99, span(c[2]),
                                   specificity(c[2])))
            out.append(cs)
        return out

    def is_pseudo(self, op, syms) -> bool:
        """Markers without bits of their own (loop_end): every candidate is an all-zero V code."""
        cs = self.candidates(op, syms)
        return bool(cs) and all(c[0] == "V" and c[1] == 0 for c in cs) and op.split()[0].lower() != "fnop"

    def classify(self, b: Bundle):
        """S-only pairable? (exactly one non-nop op that has an S form, nothing else)."""
        ops = [o for o in b.ops if o.split()[0].lower() != "nop"] or b.ops[:1]
        if len(ops) != 1:
            return None
        b1 = Bundle(ops[:1], b.labels, b.line)
        b1.syms = b.syms
        try:
            cs = self.bundle_options(b1)[0]
        except AsmError:
            return None
        sh = sym_holes(ops[0], b.syms)
        if sh:                       # relocated operand: only the widest form is used
            cs = cs[:1]
        cs = [c for c in cs if c[0] == "S"]
        return cs[0] if cs else None

    def encode_bundle(self, b: Bundle, force_s=None):
        """Full word for a bundle that is not packed into a HW pair."""
        ops = b.ops
        lows = [o.split()[0].lower() for o in ops]
        if lows[0] == "fnop":
            # vspa2-as: a leading fnop keeps only OpZ/OpX ops of the bundle (vector ops are dropped)
            rest = [o for o in ops[1:]]
            word = FMT_BITS["F1"] << 61
            for op in rest:
                for fam, code, _f in self.candidates(op, b.syms):
                    if fam in ("Z", "X"):
                        word |= code << FAMILY_LO[fam]
                        break
            return word
        real = [o for o, lw in zip(ops, lows) if lw != "nop" and not self.is_pseudo(o, b.syms)]
        if not real:
            if len(ops) > 1:          # 'nop; loop_end' and the like: a format-1 nop
                return FMT_BITS["F1"] << 61
            real = ops[:1]
        b2 = Bundle(real, b.labels, b.line)
        b2.syms = b.syms
        opts = self.bundle_options(b2)
        best = None
        for combo in combos(opts):
            fams = [c[0] for c in combo]
            used = [f for f in fams if f not in ("V", "Z", "X")]
            if len(set(used)) != len(used):
                continue
            fmt = pick_format(fams)
            if fmt is None:
                continue
            best = (fmt, combo)
            break
        if best is None:
            raise AsmError(f"line {b.line}: no format for {ops}")
        fmt, combo = best
        if fmt == "HW":
            word = 1 << 63
            for fam, code, _f in combo:
                if fam == "S":
                    word |= code << S_LO
                else:
                    word |= code << FAMILY_LO[fam]
            return word
        word = FMT_BITS[fmt] << 61
        for fam, code, _f in combo:
            word |= code << (S_HI if fam == "S" else FAMILY_LO[fam])
        return word

    # -- layout --------------------------------------------------------------------------------
    def layout(self):
        """HW pairing and addresses (in bytes) of every item; returns {section: [(addr, item, role)]}."""
        out = {}
        for name, sec in self.sections.items():
            addr = 0
            placed = []
            items = sec.items
            i = 0
            labels = {}
            # vspa2-as never packs (observed): the item right after a branch (its first delay slot),
            # and any bundle inside a hardware loop (loop_begin .. loop_end nesting depth != 0)
            nodelay = set()
            depth = 0
            shadow = 0
            for k, x in enumerate(items):
                if isinstance(x, Barrier):
                    continue
                if not isinstance(x, Bundle):
                    shadow = 0         # data between a branch and its delay slots ends the shadow
                    continue
                if depth != 0 or shadow:
                    nodelay.add(k)
                shadow = max(shadow - 1, 0)
                if is_branch(x):
                    shadow = 2         # both delay slots of a branch stay unpacked
                for op in x.ops:
                    mn = op.split()[0].lower()
                    if mn == "loop_begin":
                        depth += 1
                    elif mn == "loop_end":
                        depth -= 1
            while i < len(items):
                it = items[i]
                if isinstance(it, Barrier):
                    i += 1
                    continue
                if isinstance(it, Align):
                    for lb in it.labels:
                        labels[lb] = addr
                    addr = (addr + it.n - 1) // it.n * it.n
                    placed.append((addr, it, "align"))
                    i += 1
                    continue
                if isinstance(it, Data):
                    for lb in it.labels:
                        labels[lb] = addr
                    placed.append((addr, it, "data"))
                    addr += len(it.data)
                    i += 1
                    continue
                if isinstance(it, IppuBundle):
                    for lb in it.labels:
                        labels[lb] = addr
                    placed.append((addr, it, "ippu"))
                    addr += 4
                    i += 1
                    continue
                for lb in it.labels:
                    labels[lb] = addr
                s1 = self.classify(it) if not has_zx(it) and i not in nodelay else None
                nxt = items[i + 1] if i + 1 < len(items) else None
                if s1 is not None and isinstance(nxt, Bundle) and not nxt.labels and not has_zx(nxt) \
                        and i + 1 not in nodelay and self.classify(nxt) is not None:
                    placed.append((addr, (it, nxt), "hw2"))
                    addr += 8
                    i += 2
                    continue
                placed.append((addr, it, "word"))
                addr += 8
                i += 1
            out[name] = (placed, labels)
        return out

    def assemble(self) -> dict[str, bytes]:
        lay = self.layout()
        self.placed = lay
        res = {}
        for name, (placed, labels) in lay.items():
            buf = bytearray()
            for addr, it, role in placed:
                if len(buf) < addr:
                    buf += bytes(addr - len(buf))
                if role == "data":
                    buf += it.data
                elif role == "align":
                    continue
                elif role == "ippu":
                    w, prev = self.ippu_word(it)
                    if prev:          # loop_end: its marker bits belong to the previous bundle
                        if len(buf) < 4:
                            raise AsmError(f"line {it.line}: loop_end without a previous IPPU bundle")
                        p = int.from_bytes(buf[-4:], "little") | prev
                        buf[-4:] = p.to_bytes(4, "little")
                    buf += w.to_bytes(4, "little")
                elif role == "hw2":
                    lo, hi = it
                    clo = self.classify(lo)[1]
                    chi = self.classify(hi)[1]
                    w = (1 << 63) | (chi << S_HI) | (clo << S_LO)
                    buf += w.to_bytes(8, "little")
                else:
                    self.loop_lengths(it, labels, addr)
                    w = self.encode_bundle(it)
                    buf += w.to_bytes(8, "little")
            res[name] = bytes(buf)
        return res

    def loop_lengths(self, b: Bundle, labels, addr):
        """set.loop X, START, END: replace the labels by the body length in words (END-START)/8+1."""
        new = []
        for op in b.ops:
            mn, args = lex.split_op(op)
            if mn.lower() in ("set.loop", "setb.loop", "setc.loop"):
                lx = lex.lex(args, b.syms)
                syms = [i for i, (k, v) in enumerate(lx) if k == "sym"]
                if len(syms) == 2 and all(lx[i][1][0] in labels for i in syms):
                    s0 = labels[lx[syms[0]][1][0]] + lx[syms[0]][1][1]
                    s1 = labels[lx[syms[1]][1][0]] + lx[syms[1]][1][1]
                    n = (s1 - s0) // 8 + 1
                    keep = [x for j, x in enumerate(lx) if j not in syms]
                    while keep and keep[-1] == ("p", ","):
                        keep.pop()
                    keep += [("p", ","), ("num", n)]
                    op = f"{mn} {lex.render(keep)}"
            new.append(op)
        b.ops = new


class _StaticEval:
    pass


def _eval_static(expr: str, syms) -> int:
    lx = lex.lex(expr, syms)
    if len(lx) != 1 or lx[0][0] != "num":
        raise AsmError(f"cannot evaluate {expr!r}")
    return lx[0][1]


Front.eval_static = staticmethod(_eval_static)


def split_top(s: str) -> list[str]:
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur)
    return out


def sym_holes(op, syms) -> list[int]:
    _mn, args = lex.split_op(op)
    holes = [x for x in lex.lex(args, syms) if x[0] != "p"]
    return [i for i, x in enumerate(holes) if x[0] == "sym"]


def sym_width(form, holes) -> int:
    return sum(fd.get("width", 0) + fd.get("step", 0) for fd in form["fields"] if fd.get("hole") in holes)


def specificity(form) -> int:
    """Tie-break between same-family forms: the one accepting fewer register/keyword values wins."""
    return sum(len(fd["table"]) for fd in form["fields"] if "table" in fd)


def span(form) -> int:
    t = 0
    for fd in form["fields"]:
        if fd["kind"] == "num" and "min" in fd:
            t += fd["max"] - fd["min"]
    return t


def combos(opts):
    if not opts:
        yield []
        return
    for c in opts[0]:
        for rest in combos(opts[1:]):
            yield [c] + rest


def pick_format(fams) -> str | None:
    s = set(fams)
    core = s - {"V", "Z", "X"}
    if core == {"S"} and "V" not in s and fams.count("S") == 1:
        return "HW"
    for fmt in ("F1", "F2", "F3", "F4"):
        if s <= FORMAT_FAMILIES[fmt] and (core or fmt == "F1"):
            if fmt == "F1" and core and not core <= {"A", "B"}:
                continue
            return fmt
    return None


BRANCH = re.compile(r"^(jmp|jsr|rts|loop_break|swi)(\.|$)", re.I)


def is_branch(b) -> bool:
    return any(BRANCH.match(op.split()[0]) for op in b.ops)


def has_zx(b) -> bool:
    if not isinstance(b, Bundle):
        return True
    for op in b.ops:
        mn = op.split()[0].lower()
        if mn in ("rts", "loop_begin", "loop_end", "swbreak", "break", "fnop") or mn.startswith("rts"):
            return True
    return False


def assemble_text(text: str, enc: encode.Encoder | None = None):
    enc = enc or encode.Encoder.load(HERE / "vspa2_insns.json")
    a = Assembler(enc)
    f = Front(a)
    f.run(list(enumerate(text.splitlines(), 1)))
    return a.assemble(), a


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("src")
    ap.add_argument("-o", "--out")
    ap.add_argument("--section", default=".text")
    args = ap.parse_args(argv)
    secs, a = assemble_text(Path(args.src).read_text())
    data = secs.get(args.section, b"")
    if args.out:
        Path(args.out).write_bytes(data)
    else:
        for i in range(0, len(data), 8):
            print(f"{int.from_bytes(data[i:i + 8], 'little'):016x}")
    for ln, s in a.unsupported:
        print(f"unsupported line {ln}: {s}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
