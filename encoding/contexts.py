"""Family placement of every corpus micro-op: probe it alone and next to partners that pin a family.

Word layout (learned, see docs/ENCODING.md): F1 = 011 OpX OpB[59:43] OpA[42:24] OpV[23:2] OpZ[1:0];
F2 = 010 OpX OpC[59:24] OpV OpZ; F3 = 001 OpX OpS[59:31] OpV OpZ; F4 = 000 OpX OpD[59:2] OpZ?;
HW = 1xxx OpS-hi[59:31] OpS-lo[30:2] OpZ."""
from __future__ import annotations

import functools
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import inventory  # noqa: E402
import probe  # noqa: E402

M = lambda hi, lo: ((1 << (hi - lo + 1)) - 1) << lo  # noqa: E731
REGION = {"B": M(59, 43), "A": M(42, 24), "V": M(23, 2), "Z": M(1, 0), "X": M(60, 60),
          "C": M(59, 24), "S": M(59, 31), "D": M(59, 2), "Slo": M(30, 2), "Shi": M(59, 31)}
PARTNERS = {
    "alone": ("", 0),
    "V": ("rmad", 0x10),
    "A": ("ld [a1]+a2", 0x2b5c0000000),
    "B": ("set.prec single,single,single,single,single", 0x0055500000000000),
    "C": ("set.VRArange1 rS0, 1, 2", 0x0100020014000000),
}


PS_PARTNER = "mv g11, 1"
PARTNERS["PS"] = ("", 0)        # next line: PS_PARTNER, packed into the HW upper half


def bundle(op: str, ctx: str) -> str:
    if ctx == "PS":
        return f"{op};\n    {PS_PARTNER};"
    p = PARTNERS[ctx][0]
    return f"{op}; {p};" if p else f"{op};"


@functools.lru_cache(None)
def ps_bits() -> int:
    """Bits of PS_PARTNER as HW upper half (from its alone probe)."""
    import probe
    w = probe.word(PS_PARTNER + ";")
    return ((w >> 2) & ((1 << 29) - 1)) << 31


def fmt(w: int) -> str:
    if w >> 63:
        return "HW"
    return {3: "F1", 2: "F2", 1: "F3", 0: "F4"}[w >> 61]


def placement(w: int, ctx: str):
    """(format, family regions the op's bits touch, op bits)."""
    f = fmt(w)
    bits = w & ~(PARTNERS[ctx][1] if ctx != "PS" else ps_bits())
    bits &= (1 << 61) - 1 if f != "HW" else (1 << 60) - 1
    fams = {"F1": "XBAVZ", "F2": "XCVZ", "F3": "XSVZ", "F4": "XDZ", "HW": ["Shi", "Slo", "Z"]}[f]
    touched = [r for r in fams if bits & REGION[r]]
    return f, touched, bits


def main():
    inst = inventory.collect()
    ops = [op for v in inst.values() for op in v]
    allb = [bundle(o, c) for o in ops for c in PARTNERS]
    probe.run(allb)
    print(len(allb), "probes")


if __name__ == "__main__":
    main()
