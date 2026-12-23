"""Micro-op encoder over the learned forms (work/forms_raw.json or vspa2_insns.json)."""
from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import lex  # noqa: E402


def sig_of(lx) -> str:
    return ".".join(lex.REGCLASS[v] if k == "reg" else ("p" if k == "p" else "num" if k == "sym" else k)
                    for k, v in lx)


def key_of(op: str, syms=None, labels=frozenset()):
    mn, args = lex.split_op(op)
    lx = lex.lex(args, syms)
    return (mn.lower(), lex.skeleton(lx), sig_of(lx)), lx


def subclass(reg: str) -> str:
    if reg == "sp":
        return "sp"
    if lex.REGCLASS.get(reg) == "ag":
        return reg[0]
    return lex.REGCLASS.get(reg, reg)


class Encoder:
    def __init__(self, forms):
        self.by = {}
        for f in forms:
            mn, args = lex.split_op(f["rep"])
            k = (mn.lower(), lex.skeleton(lex.lex(args)), sig_of(lex.lex(args)))
            self.by.setdefault(k, []).append(f)

    @classmethod
    def load(cls, path=None):
        p = Path(path) if path else HERE / "work" / "forms_raw.json"
        d = json.loads(p.read_text())
        return cls(d["forms"] if isinstance(d, dict) else d)

    def candidates(self, op: str, syms=None, labels=frozenset(), symvals=None):
        """[(family, code, form)] for every form that can encode op."""
        k, lx = key_of(op, syms, labels)
        return match_forms(self.by.get(k, []), lx, subclass)


def match_forms(forms, lx, subclass_fn):
    """[(family, code, form)] for every form of `forms` whose fields accept the lexemes lx."""
    holes = [(k2, v) for k2, v in lx if k2 != "p"]
    out = []
    for f in forms:
        code = f["fixed"]
        ok = True
        for fd in f["fields"]:
            if fd["kind"] == "regset":
                regs = [str(holes[i][1]) if i < len(holes) else None for i in fd["holes"]]
                if None in regs or len(set(regs)) != len(regs) or any(r not in fd["bits"] for r in regs):
                    ok = False
                    break
                for r in regs:
                    code |= fd["bits"][r]
                continue
            if fd["hole"] >= len(holes):
                ok = False
                break
            hk, hv = holes[fd["hole"]]
            if fd["kind"] in ("reg", "id"):
                hv = str(hv).lower() if fd["kind"] == "id" else str(hv)
                if hv not in fd["table"]:
                    ok = False
                    break
                code |= fd["table"][hv]
            else:
                if hk == "sym":           # relocated operand: field left 0 for the linker
                    hv = 0
                if not fd.get("linear") or not isinstance(hv, int):
                    ok = False
                    break
                hv2 = hv
                if fd.get("xform") == "log2":
                    if hv <= 0 or hv & (hv - 1):
                        ok = False
                        break
                    hv2 = hv.bit_length() - 1
                if hv < fd["min"] or hv > fd["max"] or hv2 % (1 << fd["step"]):
                    ok = False
                    break
                u = ((hv2 >> fd["step"]) - fd.get("offset", 0)) & ((1 << fd["width"]) - 1)
                bits = fd["zero"]
                if "pos" in fd:
                    for i, q in enumerate(fd["pos"]):
                        if u >> i & 1:
                            bits ^= 1 << q
                else:
                    for i, m in enumerate(fd["bitmasks"]):
                        if u >> i & 1:
                            bits ^= m
                code |= bits
        if ok and "combos" in f:
            sub = tuple(subclass_fn(str(holes[i][1])) for i in f["combos"]["holes"])
            ok = list(sub) in f["combos"]["allowed"] or sub in f["combos"]["allowed"]
        if ok:
            out.append((f["family"], code, f))
    return out
