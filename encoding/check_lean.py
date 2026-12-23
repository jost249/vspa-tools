"""The Lean assembler (`lake build vspa-as`) against vspa2-as on the corpus (work/corpus/*.sl):
every section vspa2-as emits must be byte-identical; a non-empty section only we emit is a
difference too.

    python3 -I encoding/check_lean.py [files...] [-v]"""
from __future__ import annotations

import argparse
import collections
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import lakebin  # noqa: E402
import nxp  # noqa: E402

EXE = lakebin.BIN / "vspa-as"   # replaced by a private copy in main()


def ours(sl: Path):
    r = subprocess.run([str(EXE), str(sl)], capture_output=True, text=True)
    if r.returncode != 0:
        return None, r.stderr.strip()
    out = {}
    for ln in r.stdout.splitlines():
        name, _size, *hx = ln.split(" ")
        out[name] = bytes.fromhex(hx[0] if hx else "")
    return out, r.stderr.strip()


def one(sl: Path):
    text = sl.read_text()
    ref = nxp.sections_of_text(text)
    got, err = ours(sl)
    if got is None:
        return sl.name, "error", err, 0, 0
    ok = tot = 0
    first = None
    for name in set(ref) | {n for n, b in got.items() if b}:
        rb, ob = ref.get(name, b""), got.get(name, b"")
        step = 4 if name == ".itext" else 8
        n = max(len(rb), len(ob)) // step
        for i in range(n):
            tot += 1
            if rb[step * i:step * i + step] == ob[step * i:step * i + step]:
                ok += 1
            elif first is None:
                first = f"{name}[{i}] ref {rb[step*i:step*i+step][::-1].hex()} ours {ob[step*i:step*i+step][::-1].hex()}"
        if len(rb) != len(ob) and first is None:
            first = f"{name}: size ref {len(rb)} ours {len(ob)}"
    return sl.name, ("identical" if first is None else "differ"), first or err, ok, tot


def main(argv=None) -> int:
    global EXE
    EXE = lakebin.exe("vspa-as")
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args(argv)
    files = [Path(f) for f in a.files] or sorted((HERE / "work" / "corpus").glob("*.sl"))
    stat = collections.Counter()
    wok = wall = 0
    with ThreadPoolExecutor(8) as ex:
        for name, st, msg, ok, tot in ex.map(one, files):
            stat[st] += 1
            wok += ok
            wall += tot
            if st != "identical" or a.v:
                print(f"{st:9s} {name}: {msg}")
    print(dict(stat), f"words {wok}/{wall}")
    return 0 if stat["identical"] == len(files) else 1


if __name__ == "__main__":
    raise SystemExit(main())
