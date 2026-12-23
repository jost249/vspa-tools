"""The ELF objects of the Lean assembler (`lake build vspa-as`, `vspa-as -o x.o`) against vspa2-as's
on the corpus (work/corpus/*.sl): byte-identical file, else the first difference by part
(header, section list, section bytes, symbols, relocations, .mw_info).

    python3 -I encoding/check_elf.py [files...] [-v]"""
from __future__ import annotations

import argparse
import collections
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import elfdump  # noqa: E402
import lakebin  # noqa: E402
import nxp  # noqa: E402

EXE = lakebin.BIN / "vspa-as"   # replaced by a private copy in main()


def nxp_object(sl: Path, out: Path) -> bytes:
    subprocess.run([str(nxp.AS), *nxp.AS_FLAGS, "-o", str(out), str(sl)],
                   capture_output=True, text=True, check=False)
    return out.read_bytes()


def first_diff(a: dict, b: dict) -> str:
    ha = {k: a[k] for k in ("etype", "machine", "version", "flags", "shoff", "shstrndx")}
    hb = {k: b[k] for k in ("etype", "machine", "version", "flags", "shoff", "shstrndx")}
    if ha != hb:
        return f"header ref {ha} ours {hb}"
    sa = [s["name"] for s in a["sections"]]
    sb = [s["name"] for s in b["sections"]]
    if sa != sb:
        return f"sections ref {sa} ours {sb}"
    for x, y in zip(a["sections"], b["sections"]):
        if x["data"] != y["data"] and x["name"] not in (".symtab", ".strtab") and not x["name"].startswith(".rela"):
            return f"{x['name']} bytes differ"
        hx = {k: v for k, v in x.items() if k != "data"}
        hy = {k: v for k, v in y.items() if k != "data"}
        if hx != hy:
            return f"{x['name']} header ref {hx} ours {hy}"
    for k, (x, y) in enumerate(zip(a["symbols"], b["symbols"])):
        if x != y:
            return f"symbol {k} ref {x} ours {y}"
    if len(a["symbols"]) != len(b["symbols"]):
        return f"symbol count ref {len(a['symbols'])} ours {len(b['symbols'])}"
    if a["relocs"] != b["relocs"]:
        for sec in a["relocs"]:
            for k, (x, y) in enumerate(zip(a["relocs"][sec], b["relocs"].get(sec, []))):
                if x != y:
                    return f"{sec} reloc {k} ref {x} ours {y}"
        return "relocation count differs"
    return "string table layout differs"


def one(sl: Path):
    with tempfile.TemporaryDirectory() as d:
        ref = nxp_object(sl, Path(d) / "ref.o")
        r = subprocess.run([str(EXE), "-o", str(Path(d) / "our.o"), str(sl)],
                           capture_output=True, text=True)
        if r.returncode != 0:
            return sl.name, "error", r.stderr.strip()[:300], 0
        ours = (Path(d) / "our.o").read_bytes()
    pa, pb = elfdump.parse(ref), elfdump.parse(ours)
    nrel = sum(len(v) for v in pa["relocs"].values())
    if ref == ours:
        return sl.name, "identical", "", nrel
    return sl.name, "differ", first_diff(pa, pb), nrel


def main(argv=None) -> int:
    global EXE
    EXE = lakebin.exe("vspa-as")
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="*")
    ap.add_argument("-v", action="store_true")
    a = ap.parse_args(argv)
    files = [Path(f) for f in a.files] or sorted((HERE / "work" / "corpus").glob("*.sl"))
    with ThreadPoolExecutor(8) as ex:
        res = list(ex.map(one, files))
    c = collections.Counter(r[1] for r in res)
    for name, st, msg, _ in res:
        if st != "identical" or a.v:
            print(f"{st:9s} {name}: {msg}")
    rel = sum(r[3] for r in res if r[1] == "identical")
    print(dict(c), f"relocations in identical files {rel}/{sum(r[3] for r in res)}")
    return 0 if c.get("identical", 0) == len(res) else 1


if __name__ == "__main__":
    sys.exit(main())
