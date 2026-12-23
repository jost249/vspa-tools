"""Probe vspa2-as: assemble single bundles (each in its own file, between two fnop bundles)
and return the instruction words it produced, or the assembler's error messages.

Results are cached in work/probe_cache.json (key = bundle text)."""
from __future__ import annotations

import json
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import nxp  # noqa: E402

CACHE = HERE / "work" / "probe_cache.json"
FNOP = 0x6000000000000000
_lock = threading.Lock()
_cache: dict | None = None


def _load():
    global _cache
    if _cache is None:
        _cache = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    return _cache


def save():
    if _cache is not None:
        CACHE.parent.mkdir(parents=True, exist_ok=True)
        tmp = CACHE.with_suffix(".tmp")
        tmp.write_text(json.dumps(_cache))
        tmp.replace(CACHE)


def _one(bundle: str):
    src = f"    .section .text\n_p:\n    fnop;\n    {bundle}\n    fnop;\n"
    text, msgs = nxp.assemble(src)
    errs = [m for _l, k, m in msgs if k == "Error"]
    if text is None or errs:
        return {"ok": False, "err": errs or ["no output"]}
    w = nxp.words(text)
    if len(w) < 2 or w[0] != FNOP or w[-1] != FNOP:
        return {"ok": False, "err": ["unexpected framing " + " ".join(f"{x:016x}" for x in w)]}
    r = {"ok": True, "w": [f"{x:016x}" for x in w[1:-1]]}
    warns = [m for _l, k, m in msgs if k == "Warning"]
    if warns:
        r["warn"] = warns
    return r


def run(bundles: list[str], jobs: int = 16) -> dict[str, dict]:
    c = _load()
    todo = sorted({b for b in bundles if b not in c})
    if todo:
        with ThreadPoolExecutor(jobs) as ex:
            for b, r in zip(todo, ex.map(_one, todo)):
                c[b] = r
        save()
    return {b: c[b] for b in bundles}


def word(bundle: str) -> int | None:
    """The single word of an accepted one-word bundle, else None."""
    r = run([bundle])[bundle]
    if r["ok"] and len(r["w"]) == 1:
        return int(r["w"][0], 16)
    return None


if __name__ == "__main__":
    res = run(sys.argv[1:])
    for b, r in res.items():
        print(f"{b!r}: {r}")
