"""A small linker: objects of `vspa-as -o` to one program at fixed addresses.

    python3 -I vspa_link.py -o image.elf [-Map image.map] [--tables BASE,SIZE] [--define NAME=VALUE]... [--data BASE] OBJECT...

It places what a small program with its kernels consists of, and refuses everything else: no libraries, no IPPU code, no weak or common
symbols, no debug information, no linker script. Nothing is left out, and nothing is moved for a reason that the command line doesn't show:
- code from address 0 in the order of the objects, the sections `.init` first. `_start` has to be at 0, where the core starts;
- with --tables, the section `.rattle_tables` at BASE, in SIZE bytes, and the other data behind it;
- the other data: contents first, then what is only room (`.bss`), each in the order of the objects;
- the stack above the data. `__stack` and `_rattle_stack` are its start; the other names that a program needs come with --define.

Nothing is proved about it. In the Rattle work for this core its images are compared with the assembled texts, word by word.
"""
import argparse
import re
import struct
import sys

# The memories of the LA9310's core as its programs see them, in bytes: 4096 instruction words of 64 bits, 16 KiB of data. The stack
# grows upwards, from STACK to the end of the data memory.
CODE_SIZE, DATA_SIZE = 0x8000, 0x4000
STACK = 0x3000
DATA_BASE = 0x80  # nothing is put below, so that no variable has the address 0

PROGBITS, SYMTAB, RELA, NOBITS = 1, 2, 4, 8
WRITE, ALLOC, EXEC = 1, 2, 4
UNDEFINED, ABSOLUTE = 0, 0xFFF1
FUNC = 2
MACHINE, FLAGS = 0x40C8, 0x402
# relocations of an instruction word: type -> (lowest bit of the field, its width)
FIELD = {4: (6, 19), 5: (35, 19), 8: (24, 25), 9: (34, 19), 11: (2, 32), 13: (24, 19)}
# relocations of a data field: type -> its bytes
WIDTH = {12: 4, 2: 2, 1: 1}
PUSH, OPERATOR, STORE = 0xFD, 0xFE, 0xFF


class Refused(Exception):
    pass


class Section:
    def __init__(self, unit, name, kind, flags, data, size, align):
        self.unit, self.name, self.kind, self.flags, self.data, self.size, self.align = unit, name, kind, flags, bytearray(data), size, align
        self.address = None

    def __str__(self):
        return f"{self.unit}: {self.name}"


class Object:
    """An object file: its sections by number, its symbols (name, section or None, value, size, type, global), its relocations."""
    def __init__(self, path):
        self.path = path
        with open(path, "rb") as f:
            b = f.read()
        if len(b) < 52 or b[:6] != b"\x7fELF\x01\x01":
            raise Refused(f"{path} is no little-endian ELF32 file")
        kind, machine = struct.unpack_from("<HH", b, 16)
        if (kind, machine) != (1, MACHINE):
            raise Refused(f"{path} is no object file for VSPA")
        shoff, = struct.unpack_from("<I", b, 32)
        size, count, names = struct.unpack_from("<HHH", b, 46)
        heads = [struct.unpack_from("<10I", b, shoff + i * size) for i in range(count)]

        def text(table, at):
            start = heads[table][4] + at
            return b[start:b.index(b"\0", start)].decode()
        self.sections, self.symbols, self.relocations = {}, [], []
        for i, (name, kind, flags, _, off, n, link, info, align, _) in enumerate(heads):
            name = text(names, name)
            if flags & ALLOC and n:
                if kind not in (PROGBITS, NOBITS):
                    raise Refused(f"{path}: the section {name} has the type {kind}")
                self.sections[i] = Section(path, name, kind, flags, b[off:off + n] if kind == PROGBITS else b"", n, max(align, 1))
        for i, (name, kind, flags, _, off, n, link, info, align, _) in enumerate(heads):
            if kind == SYMTAB:
                for at in range(off, off + n, 16):
                    nm, value, sz, how, _, where = struct.unpack_from("<IIIBBH", b, at)
                    nm = text(link, nm)
                    if how >> 4 > 1 or 0xFF00 <= where != ABSOLUTE:
                        raise Refused(f"{path}: {nm} is a weak or common symbol")
                    self.symbols.append((nm, where, value, sz, how & 15, how >> 4 == 1))
            elif kind == RELA and info in self.sections:
                for at in range(off, off + n, 12):
                    where, what, add = struct.unpack_from("<IIi", b, at)
                    self.relocations.append((info, where, what & 0xFF, what >> 8, add))


def place(objects, tables, base):
    """The address of each section. -> the segments: (name, flags, address, contents, bytes in memory)"""
    every = [s for o in objects for s in o.sections.values()]
    code = [s for s in every if s.flags & EXEC]
    data = [s for s in every if not s.flags & EXEC]
    for s in code:
        if s.name.startswith((".itext", ".ippu")) or s.align % 8 and s.align > 8 or s.size % 8 or s.kind != PROGBITS:
            raise Refused(f"{s}: only code of the VCPU can be placed, in whole words of 64 bits")
    own = [s for s in data if s.name == ".rattle_tables"]
    data = [s for s in data if s.name != ".rattle_tables"]

    def lay(parts, at, end, what):
        for s in parts:
            at = -(-at // s.align) * s.align
            s.address, at = at, at + s.size
            if at > end:
                raise Refused(f"{s} does not fit: the {what} would end at {at:#x}, and there is room to {end:#x}")
        return at

    segments = []

    def segment(name, flags, parts, least=0):
        if not parts:
            return
        start = parts[0].address
        full = [s for s in parts if s.kind == PROGBITS]
        room = bytearray(max([s.address + s.size for s in full], default=start) - start)
        for s in full:
            room[s.address - start:s.address - start + s.size] = s.data
        segments.append((name, flags, start, room, parts[-1].address + parts[-1].size - start))

    code = [s for s in code if s.name == ".init"] + [s for s in code if s.name != ".init"]
    for s in code:
        s.align = max(s.align, 8)
    lay(code, 0, CODE_SIZE, "code")
    if own and not tables:
        raise Refused(f"{own[0]}: --tables has to say where the tables lie")
    if tables:
        start, size = tables
        if start < DATA_BASE or not own:
            raise Refused(f"--tables {start:#x},{size:#x}: " + ("no object has a section .rattle_tables" if not own else "too low"))
        if lay(own, start, start + size, "tables") and own[0].address != start:
            raise Refused(f"{own[0]} can't start at {start:#x}")
        base = max(base, start + size)
    data = [s for s in data if s.kind == PROGBITS] + [s for s in data if s.kind == NOBITS]
    end = lay(data, base, STACK, "data")
    segment("code", ALLOC | EXEC, code)
    segment("tables", ALLOC, own)
    segment("data", ALLOC | WRITE, data)
    return segments, end


def symbols(objects, defined):
    """name -> (address, section or None, size, type) of the global symbols"""
    found = {n: (v, None, 0, 0) for n, v in defined.items()}
    for o in objects:
        for name, where, value, size, kind, is_global in o.symbols:
            if not is_global or where == UNDEFINED:
                continue
            if name in found:
                raise Refused(f"{o.path}: there is a second {name}")
            if kind == FUNC and not size and where in o.sections:  # up to the next global name, or to the end of its section
                size = min([v for n, w, v, _, _, g in o.symbols if g and w == where and v > value], default=o.sections[where].size) - value
            if where != ABSOLUTE and where not in o.sections:
                raise Refused(f"{o.path}: {name} is in a section without contents")
            found[name] = resolve(o, where, value) + (size, kind)
    return found


def resolve(o, where, value):
    if where == ABSOLUTE:
        return value, None
    if where not in o.sections:  # a label in a section without contents
        return None, None
    s = o.sections[where]
    return s.address + value, s


def relocate(o, known):
    """Fill the fields of an object's sections. A code address counts words of four bytes, a data address half-words."""
    stacks = {}

    def value(symbol):
        name, where, val, _, _, _ = o.symbols[symbol]
        at, section = known.get(name, (None, None))[:2] if where == UNDEFINED else resolve(o, where, val)
        if at is None:
            raise Refused(f"{o.path}: {name} is not defined")
        return at, section, name

    def store(s, at, width, v, what):
        if at + width > s.size:
            raise Refused(f"{s}+{at:#x}: the field is outside of the section")
        if not -(1 << 8 * width - 1) <= v < 1 << 8 * width:
            raise Refused(f"{s}+{at:#x}: {what} = {v:#x} does not fit into {width} bytes")
        if any(s.data[at:at + width]):
            raise Refused(f"{s}+{at:#x}: the field of {what} is not empty")
        s.data[at:at + width] = (v % (1 << 8 * width)).to_bytes(width, "little")

    for number, at, kind, symbol, add in o.relocations:
        s = o.sections[number]
        if s.kind != PROGBITS:
            raise Refused(f"{s}: a relocation in a section without contents")
        where = f"{s}+{at:#x}"
        if s.flags & EXEC:
            if kind not in FIELD or at % 8 or at + 8 > s.size:
                raise Refused(f"{where}: relocation type {kind} in code")
            address, section, name = value(symbol)
            code = section is not None and bool(section.flags & EXEC)
            if kind == 8 and not code:
                raise Refused(f"{where}: a jump to {name}, which is no code")
            if kind != 8 and code and add:
                raise Refused(f"{where}: an offset to the code label {name}")
            unit = 4 if code else 2
            low, width = FIELD[kind]
            v = address + add
            if v < 0 or v % unit or v // unit >> width:
                raise Refused(f"{where}: {name} at {v:#x} does not fit into the field")
            word = int.from_bytes(s.data[at:at + 8], "little")
            if word >> low & (1 << width) - 1:
                raise Refused(f"{where}: the field of {name} is not empty")
            s.data[at:at + 8] = (word | v // unit << low).to_bytes(8, "little")
        elif kind in WIDTH:
            address, section, name = value(symbol)
            if section is not None and section.flags & EXEC:
                raise Refused(f"{where}: the address of the code {name} in data")
            v = address + add
            if kind == 12:
                if v < 0 or v % 2:
                    raise Refused(f"{where}: {name} at {v:#x} is no address of a half-word")
                v //= 2
            store(s, at, WIDTH[kind], v, name)
        elif kind == PUSH:
            v = add
            if symbol:
                address, section, name = value(symbol)
                if section is not None and section.flags & EXEC:
                    raise Refused(f"{where}: the address of the code {name} in data")
                v += address
            stacks.setdefault((number, at), []).append(v)
        elif kind == OPERATOR:
            stack = stacks.get((number, at), [])
            if add == 2 and stack:
                stack.append(~stack.pop())
            elif add in OPERATORS and len(stack) > 1:
                y, x = stack.pop(), stack.pop()
                stack.append(OPERATORS[add](x, y))
            else:
                raise Refused(f"{where}: operator {add} of an expression")
        elif kind == STORE:
            stack = stacks.pop((number, at), [])
            if len(stack) != 1 or add not in WIDTH:
                raise Refused(f"{where}: an expression that can't be read")
            v = stack[0]
            if add == 12:
                if v < 0 or v % 2:
                    raise Refused(f"{where}: the expression is {v:#x}, no address of a half-word")
                v //= 2
            store(s, at, WIDTH[add], v, "the expression")
        else:
            raise Refused(f"{where}: relocation type {kind} in data")
    if stacks:
        raise Refused(f"{o.path}: an expression without an end")


# those whose meaning is the same for any reading of the operands' signs
OPERATORS = {4: lambda x, y: x * y, 7: lambda x, y: x + y, 8: lambda x, y: x - y, 0xB: lambda x, y: x << y if 0 <= y < 32 else refuse_shift(y)}


def refuse_shift(y):
    raise Refused(f"a shift by {y}")


def local_labels(objects):
    """[(name, address, section, size, type)] of the labels that only their object knows: a reader of the image finds the targets of jumps by them"""
    return [(n, *resolve(o, where, v), size, kind) for o in objects for n, where, v, size, kind, is_global in o.symbols
            if n and not is_global and kind in (0, 1, FUNC) and where in o.sections and not n.startswith("__align_")]


def write(path, segments, known, labels):
    """The program: the segments, a section for each, and the symbols"""
    strings, table = bytearray(b"\0"), bytearray(16)

    def number(section):
        if section is None:
            return ABSOLUTE
        want = "code" if section.flags & EXEC else "tables" if section.name == ".rattle_tables" else "data"
        return 1 + [s[0] for s in segments].index(want)

    def symbol(binding, name, address, section, size, kind):
        table.extend(struct.pack("<IIIBBH", len(strings), address, size, binding << 4 | kind, 0, number(section)))
        strings.extend(name.encode() + b"\0")
    for x in labels:
        symbol(0, *x)
    for name, x in sorted(known.items(), key=lambda x: (x[1][0], x[0])):
        symbol(1, name, *x)
    names = bytearray(b"\0")
    heads, body = [bytes(40)], bytearray()
    start = 52 + 32 * len(segments)

    def add(name, kind, flags, address, data, size, link=0, info=0, align=4, entry=0):
        while (start + len(body)) % 8:
            body.append(0)
        heads.append(struct.pack("<10I", len(names), kind, flags, address, start + len(body), size, link, info, align, entry))
        names.extend(name.encode() + b"\0")
        at = start + len(body)
        body.extend(data)
        return at
    program = b""
    for name, flags, address, data, size in segments:
        at = add("." + name, PROGBITS if data else NOBITS, flags, address, data, len(data) or size, align=8)
        can = 4 | (1 if flags & EXEC else 0) | (2 if flags & WRITE else 0)
        program += struct.pack("<8I", 1, at, address, address, len(data), size, can, 8)
    n = len(segments)
    add(".symtab", SYMTAB, 0, 0, table, len(table), link=n + 2, info=1 + len(labels), entry=16)
    add(".strtab", 3, 0, 0, strings, len(strings), align=1)
    own = len(names)
    add(".shstrtab", 3, 0, 0, b"", 0, align=1)
    heads[-1] = heads[-1][:20] + struct.pack("<I", len(names)) + heads[-1][24:]
    body += names
    while (start + len(body)) % 4:
        body.append(0)
    head = b"\x7fELF\x01\x01\x01" + bytes(9) + struct.pack("<HHIIIIIHHHHHH", 2, MACHINE, 1, known["_start"][0], 52, start + len(body), FLAGS, 52, 32, n, 40, len(heads), len(heads) - 1)
    with open(path, "wb") as f:
        f.write(head + program + body + b"".join(heads))


def link(paths, out, map_file=None, tables=None, defined=None, base=DATA_BASE):
    objects = [Object(p) for p in paths]
    segments, end = place(objects, tables, base)
    names = {"__stack": STACK, "_rattle_stack": STACK, **(defined or {})}
    known = symbols(objects, names)
    if known.get("_start", (None,))[0] != 0:
        raise Refused("_start has to be at address 0: put it first in a section .init")
    for o in objects:
        relocate(o, known)
    # the contents were filled in after they were placed
    segments, end = place(objects, tables, base)
    write(out, segments, known, local_labels(objects))
    if map_file:
        with open(map_file, "w") as f:
            f.write("; address, bytes, name\n")
            for name, _, address, _, size in segments:
                f.write(f"; {address:#010x} {size:8} the {name}\n")
            for name, (address, _, size, _) in sorted(known.items(), key=lambda x: (x[1][0], x[0])):
                f.write(f"{address:#010x} {size:8} {name}\n")
    return segments, known


def pair(text):
    a, b = text.split(",")
    return int(a, 0), int(b, 0)


def main():
    p = argparse.ArgumentParser(description="Links objects of vspa-as to one program at fixed addresses.")
    p.add_argument("-o", required=True, metavar="IMAGE")
    p.add_argument("-Map", metavar="FILE", help="the address of each global symbol")
    p.add_argument("--tables", type=pair, metavar="BASE,SIZE", help="where the section .rattle_tables lies, in bytes")
    p.add_argument("--data", type=lambda x: int(x, 0), default=DATA_BASE, metavar="BASE", help="the other data starts here")
    p.add_argument("--define", action="append", default=[], metavar="NAME=VALUE")
    p.add_argument("objects", nargs="+")
    a = p.parse_args()
    defined = {}
    for d in a.define:
        name, _, v = d.partition("=")
        if not re.fullmatch(r"\w+", name) or not v:
            p.error(f"--define {d}")
        defined[name] = int(v, 0)
    try:
        segments, _ = link(a.objects, a.o, a.Map, a.tables, defined, a.data)
    except Refused as e:
        sys.exit(f"vspa_link: {e}")
    print("vspa_link: " + ", ".join(f"{size} bytes of {name} at {address:#x}" for name, _, address, _, size in segments))


if __name__ == "__main__":
    main()
