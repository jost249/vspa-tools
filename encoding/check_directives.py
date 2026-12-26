"""Directives separated by tabs (as fsvspacc writes them) and unsupported directives.

1. A source whose `.globl`, `.type`, `.size`, `.align`, `.section` take a TAB after the
   name: the object of `vspa-as` must equal that of vspa2-as, and equal our object of the same
   source with spaces.
2. Data as a compiler writes it (`DATA`: `@object` symbols, relocated `.word sym + c`, `.byte`
   to `.asciz`, `.space`, `.bss`, `.rodata`): the object of vspa2-as.
   Sections (`SECTIONS`, `SECTION_DECLS`): flags, type, alignment, order, `.mw_info` and which
   sections are written at all, by the name and by what `.section` states; vspa2-as's object, and a
   warning where vspa2-as has one. Flags and types we do not model are errors (`SECTION_REJECT`).
3. An unknown directive is an error (exit status != 0), not a silent drop.
4. Expression relocations (ENCODING.md §8): the measured shapes give the vspa2-as object, the
   shapes vspa2-as rejects or mis-assembles are errors, and a linked image has the values the
   rule predicts (`.word _x*2 + b` = byte b of `_x`).

5. Operations that don't go together in one bundle are an error (`BUNDLES`). vspa2-as refuses most of them too (docs/ENCODING.md §4).

    python3 -I encoding/check_directives.py"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_elf  # noqa: E402
import elfdump  # noqa: E402
import lakebin  # noqa: E402
import nxp  # noqa: E402

SRC = """\t.section\t.text, "ax", %progbits
\t.globl\t_f
\t.type\t_f, @function
\t.align\t2
_f:
    mv g0, 1;
    rts;
    nop;
    nop;
F_f_end:
\t.size\t_f, F_f_end - _f
"""

# Data, as a compiler writes initialised globals: each must give the vspa2-as object.
_TXT = SRC.replace("\t", " ")
DATA = {
    # words that are no operand names are symbols
    "symbol names": "    .section .text\n    mv g0, temp;\n    mv g1, order;\n    add g2, g2, first;\n"
                    "    st [a0]+1, H;\n    jmp i;\n    nop;\n    nop;\n",
    "object": """	.section	.data
	.globl	_d
	.type	_d, @object
	.align	4
_d:
	.word	1, 2, 3
	.size	_d, 12
	.type	_l, @object
_l:
	.word	7
""",
    "relocs": """    .section .data
    .word 5
_a:
    .word 6
    .globl _b
    .type _b, @object
_b:
    .word _a, _a - 2, _b + 1, _f, _f + 8, _ext + 4
    .short _a
    .byte _a
""",
    "bytes": """    .section .data
_c:
    .byte 1, 2, 3
    .2byte 4
    .4byte 5
    .short 6
    .ascii "ab"
    .asciz "c"
    .space 6
    .zero 3
    .skip 2, 0x7f
    .align 2
    .word 9
""",
    # expression relocations (ENCODING.md §8): every shape measured against vspa2-as
    "expr_relocs": """    .section .data
    .word 5
_a:
    .word 6
_b:
    .word 7
    .word _a*2, _a*2+1, _a*2-3, _a*2 + 5 - 1, 2*_a, _a*(1+1), _a*2+_b, _ext*2+4, _a<<1
    .word (_a+3)*2, -_a, -_a+1, -_a*2, -_a+_b, _a*2+(3*4), _a*4, _a+_b, _a+_b+1, _a+1+_b
    .word _a-1+_b, _a-_b, _a-_ext, _ext-_a, _a*_b, ~_a, ~(_a*2), ~_a+1, _a>>1, _a&3, _a/2
    .word _a%3, _a|1, _a^1, (_a*2+1)*2, _a*2*2, _a*2+1+_b*2, _a+1+_b*2, _a*2+(_b+1)
    .word (_a+1)+(_b+2), _a*2-_b, _a*2+_b-1, _a*2+(_b-_a), 4*_a+1, _a*1, _a*0, _a<<0, _a*-2
    .word (_a+1)<<1, _ext+_a, _a+0, _a*2-0, _a-_b+3, _b-_a-2, _a+1-_b
    .short _a+1, _a-1, _a*2, _a*2+1, _a*2-3, (_a+3)*2, -_a+1, _a-_b+3
    .byte _a+1, _a*2+1, _a*2-_b
""",
    "bss_rodata": """    .section .bss
    .globl _z
    .type _z, @object
_z:
    .space 16
    .section .rodata
    .globl _r
    .type _r, @object
_r:
    .word 7, _z
""",
}


# `.section` lines, each followed by data and, in a second source, by `.align` and code
SECTION_DECLS = """.foo|foo|".foo","ax"|.foo,"ax"|.foo, "ax"|.foo,"ax" ,@progbits|.foo,"x"|.foo,"xa"|.foo,"a"
.foo,"w"|.foo,"wa"|.foo,"awx"|.foo,""|.foo,"aw",@progbits|.foo,"aw",%nobits|.foo,"aw",@nobits
.foo,"",@nobits|.foo,"ax",@nobits|.foo,"aw",@note|.foo,"aS"|.foo,"aM"|.foo,"aMS"|.foo,"aMS",@progbits,1
.text.a|.text.|.text1|.textx|.text_x|.text_x,"ax"|.text,"ax"|.text,"aw"|.text,"a"|.text,""|.text.z,"aw"
.text.z,"a"|.text.z,""|.text.z,"x"|.text.z,"ax",@nobits|.data|.data.a|.data1|.data1.a|.datax|.data,"ax"
.data,"a"|.data,""|.data.z,"a"|.data.z,"ax"|.data.z,"awx"|.data.z,"aw"|.data.z,"aw",@nobits|.rodata
.rodata.a|.rodata1|.rodata1.a|.rodatax|.rodata,"aw"|.rodata,"a"|.rodata,""|.rodata.z,"ax"|.rodata.z,"aw"
.rodata.z,"aM",@progbits,4|.rodata.str1.1,"aMS",@progbits,1|.bss|.bss.a|.bss1|.bss,"aw"|.bss,"aw",@progbits
.bss.z,"aw"|.bss.z,"ax"|.bss.z,"a",@progbits|.bss.z,"aw",@nobits|.sbss|.sbss.a|.sbss,"a"|.sbss2|.sdata
.sdata.a|.sdata,"a"|.sdata1|.sdata2|.sdata2,"aw"|.tdata|.tdata.a|.tbss|.tbss,"aw"|.init|.init.a|.init,"aw"
.fini|.fini.x|.init_array|.init_array.a|.init_array,"a"|.init_array,"ax"|.init_array,"aw",@progbits
.fini_array|.preinit_array|.ctors|.note|.note1|.note.x,"a"|.note.GNU-stack|.note.GNU-stack,"x"
.note.GNU-stack,"",@progbits|.comment|.got|.got,"a"|.plt|.plt,"ax"|.itext|.itext,"ax"
.gnu.linkonce.b.x|.gnu.linkonce.d.x|.gnu.linkonce.t.x""".replace("\n", "|").split("|")
SECTION_REJECT = ['.foo,"q"', '.foo,"AX"', '.foo,"axG"', '.foo,"ae"', '.foo,"awT"', ".foo,ax", '.foo,1,"a"',
                  '.foo,"aw",@bits']
_RTS = "    rts;\n    nop;\n    nop;\n"
SECTIONS = {
    # the attributes of a section stay those of its first `.section`
    **{f"again {k}": f"    .section {a}\n    .long 0\n    .text\n{_RTS}    .section {b}\n    .long 1\n"
       for k, (a, b) in enumerate([
           ('.foo,"aw"', '.foo,"ax"'), ('.foo,"aw"', ".foo"), (".foo", '.foo,"aw"'), ('.foo,"ax"', '.foo,""'),
           ('.foo,"aw"', '.foo,"aw",@nobits'), ('.foo,"aw",@nobits', '.foo,"aw"'), ('.foo,"aw",@nobits', ".foo"),
           (".data", '.data,"ax"'), (".text", '.text,"aw"'), (".rodata.z", '.rodata.z,"aw"')])},
    # `.space` alone writes no section, a label, an `.align` or data does
    **{f"{n} in {d}": f"    .section {d}\n{b}"
       for d in ('.bs,"aw",@nobits', ".bss", ".bss.k", '.tx,"ax"', '.dd,"aw"', ".pl", ".data", ".text")
       for n, b in {"space": "    .space 8\n", "space twice": "    .space 8\n    .zero 4\n    .skip 2, 1\n",
                    "space and align": "    .space 6\n    .align 8\n    .space 8\n",
                    "space and data": "    .space 6\n    .short 1\n", "label and space": "_x:\n    .space 8\n",
                    "label": "_x:\n", "align": "    .align 4\n", "nothing": "",
                    "size": "    .type _x, @object\n    .size _x, 8\n    .space 8\n",
                    "relocation": "    .word _q\n_l:\n    .word _l + 1\n"}.items()},
    # `.align` counts 16-bit words in every section and raises its alignment
    **{f"{a} in {d}": f"    .section {d}\n    .long 1\n    {a}\n    .long 2\n    {a}\n{_RTS}"
       for d in ('.foo,"ax"', '.foo,"aw"', ".text", ".text.q", '.foo,"aw",@nobits')
       for a in (".align 1", ".align 2", ".align 4", ".align 8", ".align 16", ".align 32", ".balign 4",
                 ".p2align 2", ".p2align 3")},
    # a function record in `.mw_info` for a global label in an executable section
    **{f"global code label in {d}": f"    .section {d}\n    .globl _f\n_f:\n{_RTS}_g:\n    .long 1\n"
       for d in ('.t2,"ax"', '.t2,"x"', ".t2", '.t2,"aw"', '.t2,"ax",@nobits', ".text.f", ".init")},
    # code across sections: calls, a loop, HW pairs
    "code in three sections": f"""    .section .text.a,"ax",%progbits
    .globl _a
    .type _a, @function
_a:
    jsr _b;
    mv g0, 1;
    mv g1, 2;
    set.loop 4;
    nop;
    mv g2, 3; loop_begin;
    mv g3, 4; loop_end;
{_RTS}    .size _a, .-_a
    .section .fast,"ax"
    .globl _b
    .type _b, @function
_b:
    mv a0, _tab;
    ld g1, [a0]+0;
{_RTS}    .size _b, .-_b
    .section .rodata.tab,"a"
    .align 4
_tab:
    .word _a, _b, 3
""",
    # `.ippu` goes to `.itext` and `.vcpu` to `.text`; executable sections named in IPPU mode are IPPU code
    "ippu": "    .ippu\n    nop;\n",
    "ippu and vcpu": f'    .section .foo,"ax"\n    .long 1\n    .ippu\n    nop;\n    .vcpu\n{_RTS}',
    "vcpu alone": f'    .section .foo,"aw"\n    .vcpu\n{_RTS}',
    "ippu align": "    .ippu\n    nop;\n    .align 1\n    nop;\n    .align 8\n    nop;\n",
    "ippu nothing": "    .section .itext\n    .ippu\n",
    "itext first": '    .section .itext,"aw"\n    .long 1\n    .ippu\n    nop;\n',
    "itext again": "    .section .itext\n    .ippu\n    nop;\n    .vcpu\n    .section .itext\n    .long 5\n",
    **{f"ippu then {d}": f"    .ippu\n    nop;\n    .section {d}\n    .long 1\n"
       for d in ('.foo,"ax"', '.foo,"aw"', ".foo", ".text", ".text.a", ".data", ".data.k", ".itext",
                 '.bs,"aw",@nobits')},
    "ippu, itext again": '    .ippu\n_a:\n    nop;\n    .vcpu\n    .section .foo,"aw"\n_b:\n    .long 1\n'
                         "    .section .itext\n_c:\n    .long 1\n",
    **{f"expression in {d}": f"    .section {d}\n    .word _q\n_l:\n    .word _l + 1, _l * 2 + 1, _l - _q\n"
                             "    .short _l + 1\n    .byte _l + 1\n"
       for d in ('.foo,"a"', ".foo", '.foo,"x"', ".comment", ".text", ".data.k", ".note", ".tdata")},
    "ippu then .data": "    .ippu\n    nop;\n    .data\n    .long 1\n",
    "ippu then .text": "    .ippu\n    nop;\n    .text\n    .long 1\n",
}
# words with a meaning of their own as labels, where that meaning does not fit (Encode/Asm.lean, lexOp)
LABEL_WORDS = ["S0", "S1", "S2", "s1", "max", "min", "even", "all", "index", "value", "signed", "normal",
               "straight", "qam", "h2l", "R0r1", "R6R7l8", "radix2", "fft1", "padd", "S1realconj"]
# (section, line, bytes of the field)
OFFSETS = [(".section .text", f"{x};", n) for x, n in (
    ("ld g0, _s+N", 3), ("ldh g0, _s+N", 3), ("st _s+N, g0", 3), ("st _s+N, 1", 3), ("sth _s+N, g0", 3),
    ("mv a0, _s+N", 3), ("add a0, _s+N", 3), ("mv g0, _s+N", 4), ("cmp g0, _s+N", 4), ("add g0, _s+N", 4),
    ("jmp _s+N", 4), ("jsr _s+N", 4), ("jmp.eq _s+N", 4))] + [(".ippu", "jsr _s+N;", 2)] + [
    (".section .data", x, n) for x, n in ((".word _s+N", 4), (".long _s+N", 4), (".short _s+N", 2),
                                          (".byte _s+N", 1), (".word -_s+N", 4), (".word _s-_t+N", 4),
                                          (".short _s-_t+N", 2))]
# data constants at and beyond the limits of the field: same bytes and the same warnings
CONSTANTS = [f"{x} {v}" for x, n in ((".byte", 1), (".short", 2), (".2byte", 2), (".hword", 2), (".long", 4),
                                     (".word", 4), (".int", 4), (".4byte", 4), (".quad", 8))
             for m in (1 << (8 * n),)
             for v in (m - 1, m, m + 44, -m // 2, -m // 2 - 1, 1 - m, -m, -m - 1, (1 << 64) - m // 2,
                       (1 << 64) - m // 2 - 1, 1 << 64, -(1 << 64))]
CONSTANTS += [".byte 1, 300, 2, 400", ".byte 200+100", ".short 0x12345", ".space 4, 255", ".space 4, 300",
              ".zero 2, -129", ".skip 3, 256", ".space 0, 300"]
RESERVED = ["R1", "sp", "rV", "H", "half", "single", "nco_k", "S0abs", "S1real1"]
SECTIONS["loop between S1 and E1"] = """    .section .text
_f:
    set.loop g9, S1, E1;
    nop;
S1: nop; loop_begin;
    ld.normal R0; rd S1;
E1: nop; loop_end;
    set.loop 7, S1, E1;
    setB.loop g1, S1, E1;
    jmp S1;
    nop;
    nop;
    mv g0, S1;
    set.xtrm signed, max, even, value, 32;
    jmp S1+4;
    mv a3, S2;
"""
for _w in LABEL_WORDS:
    SECTIONS[f"label {_w}"] = f"    .section .text\n{_w}:\n    jmp {_w};\n    mv g0, {_w};\n    nop;\n    jsr {_w}+2;\n    nop;\n    nop;\n    jmp.eq {_w};\n"
    SECTIONS[f"symbol {_w}"] = f"    .section .text\n    .globl {_w}\n    jsr {_w};\n    mv a0, {_w};\n"
for _d in SECTION_DECLS:
    SECTIONS[f"data in {_d}"] = f"    .section {_d}\n    .long 1\n"
    SECTIONS[f"code in {_d}"] = f"    .section {_d}\n    .align 8\n{_RTS}"


def assemble(exe, flags, src: str, d: Path, name: str):
    # one directory per run and the same file name: the object records the source name
    d = d / name
    d.mkdir()
    f = d / "t.sl"
    f.write_text(src)
    o = d / "t.eln"
    r = subprocess.run([str(exe), *flags, "-o", str(o), str(f)], capture_output=True, text=True, cwd=d)
    return r, (o.read_bytes() if r.returncode == 0 and o.exists() else None)


RJ_HEAD = """    .section .data
_a:
    .word 6
_b:
    .word 7
"""
REJECT = ["3-_a*2", "-(_a*2)", "_b*2-_a*2", "_a*2-(_b+1)", "_a*2-_b+3", "_a+1<<1",
          "_a&3+1", "_a*2<<1"]

# linked check: `.word` of `_x` gives its half-word address, `_x*2 + b` byte b (ENCODING.md §8)
LINK_DATA = """    .section .data
    .globl _x
    .globl _tab
    .word 0x11111111
_x:
    .word 1, 2, 3, 4
_y:
    .word 5
_tab:
    .word _x, _x*2, _x*2+1, _x*2-3, _x+3, (_x+3)*2, _x>>1, _y-_x+3, _y-_x
    .section .text_x,"ax"
    .globl _fx
    .type _fx, @function
_fx:
    mv g0, 42;
    rts;
    nop;
    nop;
    .size _fx, .-_fx
"""
LINK_MAIN = ("extern unsigned long tab[];\nextern int fx(void);\n"
             "int main(void) { return (int)tab[0] + fx(); }\n")


def _syms(elf: bytes) -> dict[str, int]:
    import struct
    (shoff,) = struct.unpack_from("<I", elf, 32)
    shentsize, shnum = struct.unpack_from("<HH", elf, 46)
    sh = [struct.unpack_from("<10I", elf, shoff + i * shentsize) for i in range(shnum)]
    out = {}
    for s in sh:
        if s[1] != 2:
            continue
        strt = sh[s[6]]
        for k in range(s[5] // 16):
            name, value = struct.unpack_from("<II", elf, s[4] + 16 * k)
            if name:
                out[elf[strt[4] + name:elf.index(b"\0", strt[4] + name)].decode()] = value
    return out


def _read(elf: bytes, addr: int, n: int) -> bytes:
    import struct
    (shoff,) = struct.unpack_from("<I", elf, 32)
    shentsize, shnum = struct.unpack_from("<HH", elf, 46)
    for i in range(shnum):
        s = struct.unpack_from("<10I", elf, shoff + i * shentsize)
        if s[1] == 1 and s[3] <= addr and addr + n <= s[3] + s[5]:
            return elf[s[4] + addr - s[3]:s[4] + addr - s[3] + n]
    raise ValueError(f"address {addr:#x} not in a PROGBITS section")


def linked(ours, d: Path) -> bool:
    """Link the data with fsvspacc's startup and libc, once from our object and once from
    vspa2-as's: the same image, and the values the §8 rule predicts."""
    w = d / "link"
    w.mkdir()
    (w / "m.c").write_text(LINK_MAIN)
    tool = nxp.TOOL
    lib = tool / "lib" / "vspa2"
    cflags = [*nxp.CC_FLAGS, "-O3", "-Os", "-mvcpu", "-ansi", "off", "-msgstyle", "gcc",
              "-env", str(tool)]
    r = subprocess.run([str(nxp.CC), *cflags, "-isystem", str(tool / "include"), "-c", "m.c",
                        "-o", "m.eln"], cwd=w, capture_output=True, text=True)
    if r.returncode != 0:
        print(f"linked values: FAIL (fsvspacc: {r.stderr.strip()[:200]})")
        return False
    imgs = {}
    for who, exe, flags in (("ours", ours, []), ("nxp", nxp.AS, nxp.AS_FLAGS)):
        _, obj = assemble(exe, flags, LINK_DATA, d, f"link_{who}")
        if obj is None:
            print(f"linked values: FAIL ({who} did not assemble)")
            return False
        (w / f"d_{who}.eln").write_bytes(obj)
        r = subprocess.run([str(nxp.CC), *cflags, "-mem",
                            str(tool / "etc" / "vspa2_16au" / "lcf" / "vspa2_16au_sp.lcf"),
                            str(lib / "startup_au16_sp.eln"), "m.eln", f"d_{who}.eln",
                            str(lib / "libc_au16_sp.elb"), str(lib / "librt_au16_sp.elb"),
                            "-o", f"t_{who}.elf"], cwd=w, capture_output=True, text=True)
        if r.returncode != 0:
            print(f"linked values: FAIL (link {who}: {r.stderr.strip()[:200]})")
            return False
        imgs[who] = (w / f"t_{who}.elf").read_bytes()
    fx = [_read(i, _syms(i)["_fx"], 24) for i in (imgs["ours"], imgs["nxp"])]
    good = fx[0] == fx[1] and any(fx[0])
    print(f"function in .text_x linked: {'ok' if good else 'FAIL'}")
    if not good:
        return False
    sy = _syms(imgs["ours"])
    x, tab = sy["_x"], sy["_tab"]
    want = [x // 2, x, x + 1, x - 3, x // 2 + 3, x + 6, x // 4, 8 + 3, 8]   # _y = _x + 16 bytes
    got = [int.from_bytes(_read(imgs["ours"], tab + 4 * k, 4), "little") for k in range(len(want))]
    ref = [int.from_bytes(_read(imgs["nxp"], _syms(imgs["nxp"])["_tab"] + 4 * k, 4), "little")
           for k in range(len(want))]
    good = got == want and ref == want
    print(f"linked values (_x at {x:#x}): {'ok' if good else 'FAIL'}"
          + ("" if good else f" ours {[hex(v) for v in got]} vspa2-as {[hex(v) for v in ref]} "
                             f"want {[hex(v) for v in want]}"))
    return good


# a bundle, and whether it can be one
BUNDLES = [("mv a2, 5; fnop", False), ("fnop; mv a2, 5", False), ("mv a2, 5; rts", True), ("fnop; rts", True), ("rts; fnop", True), ("fnop; rts; rts", False),
           ("rts; loop_begin", False), ("loop_end; loop_end", False), ("fnop; wr.fftn", False), ("clr R0; ld R0", False), ("clr.au; clr.au", False), ("clr.au; maf", False),
           ("nop; nop", True), ("nop; nop; nop", False)]


def main() -> int:
    ours = lakebin.exe("vspa-as")
    ok = True
    with tempfile.TemporaryDirectory() as t:
        d = Path(t)
        r1, tab = assemble(ours, [], SRC, d, "tab")
        _, spc = assemble(ours, [], SRC.replace("\t", " "), d, "spc")
        _, ref = assemble(nxp.AS, nxp.AS_FLAGS, SRC, d, "nxp")
        for name, good in (("vspa-as accepts tabs", r1.returncode == 0),
                           ("tab object = space object", tab is not None and tab == spc),
                           ("tab object = vspa2-as object", tab is not None and tab == ref)):
            print(f"{name}: {'ok' if good else 'FAIL'}")
            ok &= good
        if r1.returncode != 0:
            print(r1.stderr.strip())
        if ref is None:
            print("vspa2-as did not assemble the tab source")
        for nm, body in DATA.items():
            src = _TXT + body
            rd, od = assemble(ours, [], src, d, f"o_{nm}")
            rn, on = assemble(nxp.AS, nxp.AS_FLAGS, src, d, f"n_{nm}")
            good = od is not None and od == on
            print(f"data {nm}: {'ok' if good else 'FAIL'}"
                  + ("" if good else f" (ours {rd.returncode} {len(od or b'')} B {rd.stderr.strip()[:200]}; "
                                     f"vspa2-as {rn.returncode} {len(on or b'')} B)"))
            ok &= good
        bad = 0
        for k, (nm, src) in enumerate(SECTIONS.items()):
            rd, od = assemble(ours, [], src, d, f"so{k}")
            rn, on = assemble(nxp.AS, nxp.AS_FLAGS, src, d, f"sn{k}")
            why = ""
            if on is None:
                why = "vspa2-as wrote no object: " + (rn.stdout + rn.stderr).strip()[:200]
            elif od != on:
                why = f"differs: {check_elf.first_diff(elfdump.parse(on), elfdump.parse(od))}" if od else rd.stderr.strip()[:200]
            elif ("section attributes" in rn.stderr or "section type" in rn.stderr) != ("warning" in rd.stderr):
                why = f"warnings: ours {rd.stderr.strip()[-120:]!r}, vspa2-as {rn.stderr.strip()[-120:]!r}"
            if why:
                bad += 1
                print(f"section case {nm}: FAIL ({why})")
        print(f"sections: {len(SECTIONS) - bad}/{len(SECTIONS)} as vspa2-as {'ok' if not bad else 'FAIL'}")
        ok &= not bad
        for k, e in enumerate(SECTION_REJECT):
            r, _ = assemble(ours, [], f"    .section {e}\n    .long 1\n", d, f"sj{k}")
            good = r.returncode != 0 and ".section:" in r.stderr
            print(f"refuse .section {e}: {'ok' if good else 'FAIL'}")
            ok &= good
        # shapes vspa2-as rejects or mis-links (`_a*2-_b+3` links as `_a*2-_b-3`) and precedence mixes
        # where GAS and C differ: ours must refuse them
        for k, e in enumerate(REJECT):
            r, _ = assemble(ours, [], _TXT + RJ_HEAD + f"    .word {e}\n", d, f"rj{k}")
            good = r.returncode != 0 and "as a relocation" in r.stderr
            print(f"refuse .word {e}: {'ok' if good else 'FAIL'}")
            ok &= good
        for k, w in enumerate(RESERVED):
            src = f"{_TXT}    jmp {w};\n"
            r, _ = assemble(ours, [], src, d, f"wo{k}")
            rn, _ = assemble(nxp.AS, nxp.AS_FLAGS, src, d, f"wn{k}")
            good = r.returncode != 0 and "No version" in rn.stdout + rn.stderr
            print(f"refuse the label {w}: {'ok' if good else 'FAIL'}")
            ok &= good
        bad = 0
        for k, c in enumerate(CONSTANTS):
            src = f"    .section .data\n    {c}\n"
            r, o = assemble(ours, [], src, d, f"co{k}")
            rn, on = assemble(nxp.AS, nxp.AS_FLAGS, src, d, f"cn{k}")
            # vspa2-as repeats the warning for every byte `.space` fills, ours gives it once
            w, wn = ([m[1] for m in re.finditer(r":\d+: [Ww]arning: (.*)", x.stdout + x.stderr)] for x in (r, rn))
            if c.split()[0] in (".space", ".skip", ".zero"):
                wn = wn[:1]
            if on is None or o != on or w != wn or r.returncode != rn.returncode:
                bad += 1
                print(f"constant {c}: FAIL (ours {w}, vspa2-as {wn}, same object {o == on})")
        print(f"data constants: {len(CONSTANTS) - bad}/{len(CONSTANTS)} as vspa2-as {'ok' if not bad else 'FAIL'}")
        ok &= not bad
        # the constant beside a symbol: the last ones that fit give the same object, the next are refused
        for k, (head, line, n) in enumerate(OFFSETS):
            m, why = 1 << (8 * n), ""
            for v, fits in ((-m, True), (m - 1, True), (-m - 1, False), (m, False), (-2 * m, False),
                            ((1 << 32) + 4, False), (-(1 << 32) - 4, False)):
                src = f"    {head}\n    {line.replace('+N', f'{v:+d}')}\n"
                r, o = assemble(ours, [], src, d, f"fo{k}_{v}")
                _, on = assemble(nxp.AS, nxp.AS_FLAGS, src, d, f"fn{k}_{v}")
                if (o is not None) != fits or o != on or (not fits and "does not fit" not in r.stderr):
                    why += f" {v}"
            print(f"offset limits of {line}: {'ok' if not why else 'FAIL at' + why}")
            ok &= not why
        ok &= linked(ours, d)
        r2, _ = assemble(ours, [], SRC + "\t.frobnicate\t1\n", d, "bad")
        good = r2.returncode != 0 and "unsupported directive" in r2.stderr
        print(f"unknown directive is an error: {'ok' if good else 'FAIL'}")
        ok &= good
        why = ""
        for k, (bundle, fits) in enumerate(BUNDLES):
            src = f"    .section .text\n    {bundle};\n"
            r, o = assemble(ours, [], src, d, f"bo{k}")
            _, on = assemble(nxp.AS, nxp.AS_FLAGS, src, d, f"bn{k}")
            if (o is not None) != fits or (fits and o != on) or (not fits and "can't be one bundle" not in r.stderr):
                why += f" `{bundle}`"
        print(f"bundles that don't go together are errors: {'ok' if not why else 'FAIL at' + why}")
        ok &= not why
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
