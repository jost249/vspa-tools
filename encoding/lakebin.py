"""Private copies of this package's Lean executables, one set per run.

A concurrent `lake build` relinks an executable while
another script runs it (it vanishes for a moment, or a check mixes two versions). `exe(name)`
builds the executable once per run, copies it into a temporary directory of this run (removed
at exit) and returns the copy, which no later relink touches. A copy taken while the original
changed under it is retaken.

    from lakebin import exe
    subprocess.run([exe("vspa-as"), ...])

From a shell script: `python3 -I encoding/lakebin.py NAME DIR` builds NAME, copies it into DIR
(which the script owns and removes) and prints the copy's path."""
from __future__ import annotations

import atexit
import hashlib
import os
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake" / "build" / "bin"
_dir: Path | None = None
_cache: dict[str, Path] = {}


def _lake() -> str:
    return shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")


def _digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def exe(name: str) -> Path:
    global _dir
    if name in _cache:
        return _cache[name]
    if _dir is None:
        _dir = Path(tempfile.mkdtemp(prefix="vspa-bin-"))
        atexit.register(shutil.rmtree, _dir, True)
        if signal.getsignal(signal.SIGTERM) is signal.SIG_DFL:
            # a killed run removes its copies as well (atexit runs on SystemExit)
            signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    dst = _dir / name
    for _attempt in range(5):
        r = subprocess.run([_lake(), "build", name], cwd=ROOT, capture_output=True, text=True)
        if r.returncode != 0:
            raise SystemExit(f"lake build {name} failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
        src = BIN / name
        try:
            before = _digest(src)
            tmp = _dir / (name + ".part")
            shutil.copy2(src, tmp)
            if _digest(tmp) != before or _digest(src) != before:
                continue            # relinked while copying: take it again
            os.replace(tmp, dst)
        except FileNotFoundError:
            continue                # relink in progress
        _cache[name] = dst
        return dst
    raise SystemExit(f"{name}: could not take a stable copy of {src}")


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print("usage: lakebin.py NAME DIR", file=sys.stderr)
        return 2
    name, d = argv
    src = exe(name)
    dst = Path(d) / name
    shutil.copy2(src, dst.with_suffix(".part"))
    os.replace(dst.with_suffix(".part"), dst)
    print(dst)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
