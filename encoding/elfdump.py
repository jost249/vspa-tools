"""Minimal ELF32 reader for vspa2-as objects (for comparing our object writer with vspa2-as).

    python3 -I encoding/elfdump.py file.o     # sections, symbols, relocations, .mw_info"""
from __future__ import annotations

import struct
import sys


def parse(data: bytes) -> dict:
    hdr = struct.unpack_from("<16sHHIIIIIHHHHHH", data, 0)
    (_id, etype, mach, ver, entry, phoff, shoff, flags, ehsize, phentsize, phnum, shentsize, shnum,
     shstrndx) = hdr
    sh = [struct.unpack_from("<10I", data, shoff + i * shentsize) for i in range(shnum)]
    stro = sh[shstrndx][4]

    def nm(off, base=stro):
        return data[base + off:data.index(b"\0", base + off)].decode()
    secs = []
    for s in sh:
        name, typ, fl, addr, off, size, link, info, align, es = s
        secs.append({"name": nm(name), "type": typ, "flags": fl, "addr": addr, "off": off, "size": size,
                     "link": link, "info": info, "align": align, "entsize": es,
                     "data": data[off:off + size] if typ != 8 else b""})
    out = {"etype": etype, "machine": mach, "version": ver, "flags": flags, "shoff": shoff,
           "shstrndx": shstrndx, "sections": secs, "symbols": [], "relocs": {}}
    for s in secs:
        if s["type"] == 2:      # SYMTAB
            strtab = secs[s["link"]]
            for i in range(s["size"] // 16):
                n, v, sz, info, other, shn = struct.unpack_from("<IIIBBH", s["data"], 16 * i)
                name = strtab["data"][n:strtab["data"].index(b"\0", n)].decode()
                out["symbols"].append({"name": name, "value": v, "size": sz, "bind": info >> 4,
                                       "type": info & 15, "other": other, "shndx": shn})
    for s in secs:
        if s["type"] in (4, 9):
            es = 12 if s["type"] == 4 else 8
            rs = []
            for i in range(s["size"] // es):
                if es == 12:
                    off, info, add = struct.unpack_from("<IIi", s["data"], 12 * i)
                else:
                    off, info = struct.unpack_from("<II", s["data"], 8 * i)
                    add = None
                rs.append({"offset": off, "sym": info >> 8, "type": info & 255, "addend": add})
            out["relocs"][secs[s["info"]]["name"]] = rs
    return out


def main():
    d = parse(open(sys.argv[1], "rb").read())
    print({k: v for k, v in d.items() if k not in ("sections", "symbols", "relocs")})
    for i, s in enumerate(d["sections"]):
        print(i, {k: v for k, v in s.items() if k != "data"}, s["data"][:48].hex() if s["type"] not in (1,) else "")
    for i, s in enumerate(d["symbols"]):
        print("sym", i, s)
    for sec, rs in d["relocs"].items():
        for r in rs:
            print("rel", sec, r, d["symbols"][r["sym"]]["name"])


if __name__ == "__main__":
    main()
