"""Micro-op inventory of the preprocessed corpus (work/corpus/*.sl): every distinct micro-op text
outside macro bodies, grouped by mnemonic and operand shape."""
from __future__ import annotations

import collections
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
LABEL = re.compile(r"^\s*([A-Za-z_.$][\w.$]*)\s*:(?!:)")
REG = r"(?:g\d+|a\d+|sp|R\d|rS0|rS1|rS2|rV|rSt|S0|S1|S2)"
NUM = r"(?:0x[0-9a-fA-F]+|\d+)"


def strip_comment(ln: str) -> str:
    for c in ("//", "#"):
        if c in ln:
            ln = ln[:ln.index(c)]
    return ln.strip()


def bundles_of(text: str):
    """Yield (lineno, label or None, [ops]) for instruction lines; skips directives/macro bodies."""
    depth = 0
    for i, raw in enumerate(text.splitlines(), 1):
        ln = strip_comment(raw)
        if not ln or ln.startswith("#"):
            continue
        low = ln.lower()
        if low.startswith(".macro"):
            depth += 1
            continue
        if low.startswith(".endm"):
            depth -= 1
            continue
        if depth:
            continue
        lab = None
        m = LABEL.match(ln)
        if m:
            lab = m.group(1)
            ln = ln[m.end():].strip()
        if not ln or ln.startswith("."):
            continue
        ops = [o.strip() for o in ln.split(";") if o.strip()]
        if ops:
            yield i, lab, ops


def shape(op: str) -> tuple[str, str]:
    p = op.split(None, 1)
    mn = p[0]
    args = p[1] if len(p) > 1 else ""
    s = re.sub(r"\b" + REG + r"\b", "%", args)
    s = re.sub(r"[-+]?\s*\b" + NUM + r"\b", "#", s)
    s = re.sub(r"\s+", "", s)
    return mn.lower(), s


class _Collect:
    """Back end for asm.Front that only records the micro-ops (after macro/.rept expansion)."""

    def __init__(self, inst):
        self.inst = inst
        self.ippu = False

    def barrier(self, line):
        pass

    def label(self, line, labels):
        pass

    def statement(self, line, labels, s, syms):
        low = s.lower()
        if low.startswith("."):
            if low.startswith(".ippu"):
                self.ippu = True
            elif low.startswith(".vcpu"):
                self.ippu = False
            return
        if self.ippu:
            return
        import lex
        for op in [o.strip() for o in s.split(";") if o.strip()]:
            mn, args = lex.split_op(op)
            # fold .set symbols so that expanded macro operands become plain numbers
            lx = lex.lex(args, syms)
            if any(k == "id" and v in syms for k, v in lx):
                continue
            text = f"{mn} {lex.render(lx)}".strip() if syms and any(k in ("num",) for k, _ in lx) else op
            self.inst[shape(text)][re.sub(r"\s+", " ", text)] += 1


def collect():
    import asm
    inst = collections.defaultdict(collections.Counter)
    for sl in sorted((HERE / "work" / "corpus").glob("*.sl")):
        f = asm.Front(_Collect(inst))
        try:
            f.run(list(enumerate(sl.read_text().splitlines(), 1)))
        except Exception as e:  # noqa: BLE001
            print(f"inventory: {sl.name}: {e}")
    return inst


if __name__ == "__main__":
    inst = collect()
    print(len(inst), "shapes", sum(len(v) for v in inst.values()), "distinct ops")
