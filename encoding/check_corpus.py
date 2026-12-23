"""Corpus validation: our asm.py bytes == vspa2-as bytes for every preprocessed corpus kernel
(work/corpus/*.sl). Prints per-kernel status and the first differing words."""
from __future__ import annotations

import argparse
import collections
import sys
import traceback
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import asm  # noqa: E402
import encode  # noqa: E402
import nxp  # noqa: E402


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args(argv)
    enc = encode.Encoder.load(HERE / "vspa2_insns.json")
    files = [Path(f) for f in a.files] or sorted((HERE / "work" / "corpus").glob("*.sl"))
    stat = collections.Counter()
    words_ok = words_all = 0
    reasons = collections.Counter()
    for sl in files:
        text = sl.read_text()
        ref, msgs = nxp.assemble(text)
        if ref is None:
            stat["ref-fail"] += 1
            continue
        refsecs = nxp.sections_of_text(text)
        try:
            ours, A = asm.assemble_text(text, enc)
        except Exception as e:  # noqa: BLE001
            stat["asm-error"] += 1
            reasons[str(e)[:90]] += 1
            if a.v:
                print(f"ERR  {sl.name}: {e}")
                traceback.print_exc()
            continue
        bad = []
        for name, rb in refsecs.items():
            ob = ours.get(name, b"")
            n = max(len(rb), len(ob)) // 8
            for i in range(n):
                r = int.from_bytes(rb[8 * i:8 * i + 8].ljust(8, b"\0"), "little")
                o = int.from_bytes(ob[8 * i:8 * i + 8].ljust(8, b"\0"), "little")
                words_all += 1
                if r == o:
                    words_ok += 1
                else:
                    bad.append((name, i, r, o))
        if A.unsupported:
            stat["has-unsupported"] += 1
        if not bad:
            stat["identical"] += 1
            if a.v:
                print(f"OK   {sl.name}")
        else:
            stat["differ"] += 1
            name, i, r, o = bad[0]
            print(f"DIFF {sl.name}: {len(bad)} words; first {name}[{i}] ref {r:016x} ours {o:016x}")
            if a.v:
                placed, _l = A.placed[name]
                lines = text.splitlines()
                for addr, it, role in placed:
                    if abs(addr // 8 - i) <= 3:
                        items = it if isinstance(it, tuple) else (it,)
                        for x in items:
                            print(f"      [{addr // 8}] {role:5s} L{x.line}: {lines[x.line - 1].strip()[:110]}")
    print(dict(stat), f"words {words_ok}/{words_all}")
    for r, c in reasons.most_common(15):
        print(c, r)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
