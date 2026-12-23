"""Preprocess the kernels that the encoding tables are learned from into encoding/work/corpus/*.sl:
the public part of the timing corpus (tests/timing/corpus/wifi and vspa-lib), and
our own example lines and timing probe (encoding/forms). Nothing else is needed to make the tables again.

    python3 -I encoding/corpus.py [--headers DIR]... [--with DIR]...

--headers DIR  look up #include files below DIR (not in build/ or worktrees). Default: the checkouts
               la9310-wifi and la931x_vspa_common under $VSPA_SRC_ROOT.
--with DIR     also take every .sx file below DIR, for wider checks of the assembler.
The .sl files are what both vspa2-as and encoding/asm.py consume, so cpp differences do not matter.
"""
from __future__ import annotations

import argparse
import os
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import nxp  # noqa: E402

CORPUS = HERE.parent / "tests" / "timing" / "corpus"
PUBLIC = ["wifi", "vspa-lib"]
# no kernels, but forms that the kernels above do not use
EXTRA = sorted((HERE / "forms").glob("*.sx"))
OUT = HERE / "work" / "corpus"
HEADER_REPOS = ["la9310-wifi", "la931x_vspa_common"]


def header_dirs(roots: list[Path]) -> list[Path]:
    dirs = []
    for base in roots:
        for dp, dn, fn in os.walk(base):
            dn[:] = sorted(x for x in dn if x not in (".git", "build", ".claude", "node_modules", ".lake"))
            if any(f.endswith(".h") for f in fn):
                dirs.append(Path(dp))
    return dirs


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--headers", type=Path, action="append", metavar="DIR")
    ap.add_argument("--with", dest="more", type=Path, action="append", default=[], metavar="DIR")
    a = ap.parse_args()
    root = os.environ.get("VSPA_SRC_ROOT")
    hroots = a.headers or ([Path(root) / r for r in HEADER_REPOS] if root else [])
    for h in [*hroots, *a.more]:
        if not h.is_dir():
            ap.error(f"{h} is not a directory")
    if not hroots:
        print("no header directory (--headers or VSPA_SRC_ROOT): macros from headers stay unexpanded, "
              "do not learn from this")
    # (source, output name)
    srcs = [(p, p.relative_to(CORPUS)) for d in PUBLIC for p in sorted((CORPUS / d).rglob("*.sx"))]
    srcs += [(p, Path(p.parent.parent.name) / p.name) for p in EXTRA]
    for d in a.more:
        srcs += [(p, p.relative_to(d)) for p in sorted(d.rglob("*.sx"))]
    srcs = list({rel: (p, rel) for p, rel in srcs}.values())
    OUT.mkdir(parents=True, exist_ok=True)
    for old in OUT.glob("*.sl"):      # no kernels of an earlier run with other options
        old.unlink()
    hd = header_dirs(hroots)

    def one(src):
        sx, rel = src
        out = OUT / (str(rel).replace("/", "__")[:-3] + ".sl")
        ok, err = nxp.preprocess(sx, [sx.parent, *hd], out)
        return rel, ok, err

    with ThreadPoolExecutor(8) as ex:
        res = list(ex.map(one, srcs))
    bad = [(r, e) for r, ok, e in res if not ok]
    for r, e in bad:
        print(f"FAIL {r}: {e.strip().splitlines()[-1] if e.strip() else '?'}")
    print(f"{len(res) - len(bad)}/{len(res)} preprocessed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
