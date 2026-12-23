"""Thin wrappers around the NXP VSPA2 tools (vspa2-as; fsvspacc for the link tests) and an ELF .text reader.

The tools are i386 static binaries: they run on x86-64 Linux hosts that have an i386 loader.
VSPA_TOOL selects the toolchain (default /opt/VSPA_Tools_vbeta_14_00_781).
"""
from __future__ import annotations

import os
import re
import struct
import subprocess
import tempfile
from pathlib import Path

TOOL = Path(os.environ.get("VSPA_TOOL", "/opt/VSPA_Tools_vbeta_14_00_781"))
AS = TOOL / "bin" / "vspa2-as"
CC = TOOL / "bin" / "fsvspacc"
# exactly what fsvspacc passes (seen with -v): -mvcpu -core_type=sp -mau16
AS_FLAGS = ["-mvcpu", "-core_type=sp", "-mau16"]
CC_FLAGS = ["-arch", "vspa2", "-au_count", "16", "-core_type", "sp", "-DVSPA2"]


def sections(data: bytes) -> dict[str, bytes]:
    """name -> contents of every section of an ELF32 LE file."""
    (shoff,) = struct.unpack_from("<I", data, 32)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 46)
    sh = [struct.unpack_from("<10I", data, shoff + i * shentsize) for i in range(shnum)]
    stro = sh[shstrndx][4]
    out = {}
    for s in sh:
        name = data[stro + s[0]:data.index(b"\0", stro + s[0])].decode()
        out[name] = data[s[4]:s[4] + s[5]] if s[1] != 8 else b""
    return out


def words(text: bytes) -> list[int]:
    """64-bit instruction words of a .text section (little-endian per word)."""
    return [int.from_bytes(text[i:i + 8], "little") for i in range(0, len(text) - 7, 8)]


ERR = re.compile(r"^[^:]*:(\d+): (Error|Warning): (.*)$")


def assemble(src: str, extra: list[str] | None = None, workdir: str | None = None):
    """Assemble source text. Returns (text_bytes or None, [(line, kind, msg)])."""
    with tempfile.TemporaryDirectory(dir=workdir) as d:
        s = Path(d) / "p.s"
        o = Path(d) / "p.o"
        s.write_text(src)
        r = subprocess.run([str(AS), *AS_FLAGS, *(extra or []), "-o", str(o), str(s)],
                           capture_output=True, text=True)
        msgs = []
        for ln in (r.stdout + r.stderr).splitlines():
            m = ERR.match(ln)
            if m:
                msgs.append((int(m.group(1)), m.group(2), m.group(3)))
        if r.returncode != 0 or not o.exists():
            return None, msgs
        return sections(o.read_bytes()).get(".text", b""), msgs


def preprocess(sx: Path, incs: list[Path], out: Path) -> tuple[bool, str]:
    """C-preprocess an .sx into out, with the host's cpp and the macros fsvspacc defines."""
    args = ["cpp", "-undef", "-nostdinc", "-x", "assembler-with-cpp", "-D__AU_COUNT__=16", "-D__VSPA2__=1",
            "-DVSPA2", *[f"-I{i}" for i in incs], str(sx)]
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode != 0:
        return False, r.stderr[-2000:]
    out.write_text(r.stdout)
    return True, ""


def sections_of_text(src: str) -> dict[str, bytes]:
    """Contents of the allocated progbits sections vspa2-as produces for src."""
    with tempfile.TemporaryDirectory() as d:
        s = Path(d) / "p.s"
        o = Path(d) / "p.o"
        s.write_text(src)
        subprocess.run([str(AS), *AS_FLAGS, "-o", str(o), str(s)], capture_output=True)
        if not o.exists():
            return {}
        data = o.read_bytes()
    (shoff,) = struct.unpack_from("<I", data, 32)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 46)
    sh = [struct.unpack_from("<10I", data, shoff + i * shentsize) for i in range(shnum)]
    stro = sh[shstrndx][4]
    out = {}
    for x in sh:
        name = data[stro + x[0]:data.index(b"\0", stro + x[0])].decode()
        if x[1] == 1 and x[2] & 2:      # SHT_PROGBITS, SHF_ALLOC
            out[name] = data[x[4]:x[4] + x[5]]
    return out
