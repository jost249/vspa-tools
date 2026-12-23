"""Generate the LLVM TableGen form list VSPAGenForms.td (llvm-vspa) from the learned forms
(vspa2_insns.json), the enumeration names (enums.json) and the timing classes of the Lean
checker (VspaModel/Timing/Classify.lean).

    python3 -I encoding/gen_td.py OUT.td [--model DIR]

(--model: read the inputs of another vspa-tools checkout instead of this one.)

Read-only on everything in vspa-tools; it writes only OUT. Every learned form becomes one
TableGen record `VG_<family>_<name>` of the llvm-vspa class `VGForm` (VSPAGenFormsBase.td there):
its assembly string, its operands and a timing mix-in `VGT_<class>` named after the classes the
timing checker distinguishes (AU op, SAU op, rd, wr, Rx commit, ...). The backend gives the
mix-ins their register effects and latencies; this file only says what the forms are.

Operands, one per hole of the skeleton (`%` register, `#` number, `@` name):
  - a register field that takes all g registers: GPR; all a registers: AR (a field that takes
    both: AR inside [ ], else GPR; sp is not offered); a proper subset: a generated class
  - a register field over AU or VRA names (R0..R7, S0..S2, rS0..rSt) and a name field: an
    enumeration operand `VGEnum<T>`, its value the field's code shifted down to bit 0; the
    spellings go to the searchable table VGEnumEntry (Enum, Value, Name)
  - a name or register field with one spelling and no bits: literal text
  - a number field: `VGImm<min, max, step>` (the assembly value; step = log2 of its unit)
Forms with a register-set field (pushm/popm/ldm/stm) are left out and listed at the end.

Destinations: for the scalar families (S, D, B, C, A) the first register operand is an output
when the stem writes it (not st*, cmp, btst, jmp/jsr, fill, push, set.*). It is tied to an input
of the same register when it is the only register operand of an arithmetic form (`add g4, 1`).
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

MODEL = Path(__file__).resolve().parent.parent
if "--model" in sys.argv:
    i = sys.argv.index("--model")
    MODEL = Path(sys.argv[i + 1]).resolve()
    del sys.argv[i:i + 2]
FORMS = MODEL / "encoding" / "vspa2_insns.json"
ENUMS = MODEL / "encoding" / "enums.json"
CLASSIFY = MODEL / "VspaModel" / "Timing" / "Classify.lean"

# stems that never write their first register operand
NODEF = {"st", "sth", "stm", "cmp", "btst", "jmp", "jsr", "rts", "fill", "push", "pushm",
         "popm", "done", "nop", "set", "swi", "loop_break", "loop_begin", "loop_end"}
# stems whose single register operand is a pure destination (no tie)
PURE = {"mv", "mvh", "ld", "ldh", "mvip", "lfsr", "xtrm"}


def lean_list(text: str, name: str) -> list[str]:
    m = re.search(rf"def {name} : List String := \[([^\]]*)\]", text)
    if not m:
        raise SystemExit(f"gen_td: {name} not found in {CLASSIFY.name}")
    return re.findall(r'"([^"]*)"', m.group(1))


def split_mnemonic(m: str) -> tuple[str, list[str]]:
    """Timing/Classify.lean splitMnemonic: lower-case stem without the slot letter, suffixes."""
    b, *sfx = m.split(".")
    if len(b) >= 3 and b[-1] in "ABCSD":
        b = b[:-1]
    return b.lower(), [s.lower() for s in sfx]


def spelling(f: dict) -> str:
    """The mnemonic in the case the assembler spells it (from the representative form)."""
    mn = f["rep"].split()[0] if f["rep"] else f["mnemonic"]
    if mn.lower() != f["mnemonic"].lower():
        raise SystemExit(f"gen_td: rep {f['rep']!r} does not start with {f['mnemonic']!r}")
    return mn


def tclass(f: dict, au: list[str], sau: list[str]) -> str:
    stem, sfx = split_mnemonic(spelling(f))
    fam = f["family"]
    if f["sig"] == "" and stem in au:
        return "sau_op" if "sau" in sfx else "au_op"
    if f["sig"] == "" and stem in sau:
        return "sau_op"
    if stem == "clr" and sfx == ["au"]:
        return "clr_au"
    if fam == "V" and stem == "rd":
        return "rd"
    if fam == "V" and stem == "wr":
        return "wr_sau" if sfx == ["fn"] else "wr"
    if fam == "V" and stem == "ld":
        return "commit"
    if fam == "V" and stem in ("ror", "rol", "rrt", "rcp", "nco"):
        return "sau_op" if stem in sau or stem == "nco" else "rot"
    if fam == "V" and stem == "fnop":
        return "fnop"
    if fam == "V" and stem == "clr":
        return "clr_r"
    if stem == "set" and sfx and sfx[0] in ("smode", "prec", "rot", "xtrm", "nco"):
        return "mode"
    if stem in ("set", "mv") and sfx and sfx[0] in ("vraptr", "vraincr", "vrarange1", "vrarange2"):
        return "vra"
    if stem == "clr" and sfx == ["vra"]:
        return "vra"
    if fam == "A" and stem == "ld":
        return "vload"
    if fam == "A" and stem == "st":
        return "vstore"
    # VRA readers outside the A family (🧪 ISS 2026-12-22, docs/RULES.md T17-vra-read-use,
    # T17-xtrm-use): st.high / st.low store R[rSt] like st.laddr; mv.w / mv.h gX, [rS0] read the
    # VRA word into gX (seen from the 2nd bundle on); xtrm searches the VRA through rS2 over
    # several bundles and writes gX / aU after a latency that depends on set.xtrm and S2prec
    if stem == "st" and sfx and sfx[0] in ("high", "low"):
        return "vstore"
    if stem == "mv" and sfx in (["w"], ["h"]) and f["sig"] == "ag.p.p.r.p":
        return "vread"
    if stem == "xtrm":
        return "xtrm"
    if stem in ("fill",) or (stem == "mv" and f["sig"].startswith("p.r")):
        return "vfill"
    if fam in "VZ":
        return "other_v"
    return "scalar"


def in_brackets(sk: str, hole: int) -> bool:
    """Is hole number `hole` of skeleton `sk` inside [ ]?"""
    depth, h = 0, 0
    for c in sk:
        if c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
        elif c in "%#@":
            if h == hole:
                return depth > 0
            h += 1
    return False


def low(mask: int) -> int:
    return (mask & -mask).bit_length() - 1


class Gen:
    def __init__(self):
        self.forms = json.loads(FORMS.read_text())
        self.enum_names = json.loads(ENUMS.read_text())
        lean = CLASSIFY.read_text()
        self.au = lean_list(lean, "auStems")
        self.sau = lean_list(lean, "sauStems")
        self.tables: dict[tuple, int] = {}   # ((value, name), ...) -> table id
        self.names: dict[str, int] = {}
        self.regclasses: dict[tuple, str] = {}
        self.skipped: list[str] = []

    def table(self, items: dict[str, int], mask: int) -> int:
        sh = low(mask)
        by_val: dict[int, str] = {}
        order = {n.lower(): i for e in self.enum_names.values() for i, n in enumerate(e)}
        canon = {n.lower(): n for e in self.enum_names.values() for n in e}
        for n, v in sorted(items.items(), key=lambda kv: (order.get(kv[0].lower(), 999), kv[0])):
            # aliases (same code): the first spelling prints; enums.json gives the case
            by_val.setdefault(v >> sh, canon.get(n.lower(), n))
        key = tuple(sorted(by_val.items()))
        return self.tables.setdefault(key, len(self.tables))

    def regclass(self, names: list[str], addr: bool) -> str:
        """GPR / AR when the field takes all allocatable g / a registers (an address operand
        in brackets: AR first; sp and the other file are then not used), else a generated
        class of exactly the registers the field takes."""
        has_g = all(f"g{i}" in names for i in range(12))
        has_a = all(f"a{i}" in names for i in range(20))
        if has_a and (addr or not has_g):
            return "AR"
        if has_g:
            return "GPR"
        key = tuple(sorted(names, key=lambda n: (n[0], int(n[1:]) if n[1:].isdigit() else -1)))
        return self.regclasses.setdefault(key, f"VGRC{len(self.regclasses)}")

    def operand(self, fd: dict, h: int, addr: bool = False):
        """(dag operand or None, literal text or None) for one hole."""
        k = fd["kind"]
        if k == "num":
            step = fd["step"]
            return f"VGImm<{fd['min']}, {fd['max']}, {step}>:$h{h}", None
        if k == "regset":
            return None, None
        t = fd["table"]
        if fd["mask"] == 0:
            if len(t) == 1:
                return None, next(iter(t))
            return None, None
        names = list(t)
        if k == "reg" and all(re.fullmatch(r"[ga]\d+|sp", n) for n in names):
            return f"{self.regclass(names, addr)}:$h{h}", None
        if k == "reg" and any(re.fullmatch(r"[ga]\d+|sp|as\d+", n) for n in names):
            return None, None
        return f"VGEnum{self.table(t, fd['mask'])}:$h{h}", None

    def form(self, f: dict):
        sk = f["skeleton"]
        fields = f["fields"]
        holes = []
        for h in range(sum(sk.count(c) for c in "%#@")):
            fds = [fd for fd in fields if fd.get("hole") == h or h in fd.get("holes", [])]
            if not fds:
                return None, f"hole {h} has no field"
            op, lit = self.operand(fds[0], h, addr=in_brackets(sk, h))
            if op is None and lit is None:
                return None, f"{fds[0]['kind']} field at hole {h}"
            holes.append((op, lit))
        # assembly string
        out, h = [], 0
        for i, c in enumerate(sk):
            if c in "%#@":
                op, lit = holes[h]
                if op and op.startswith("VGImm") and i and sk[i - 1] in "%]":
                    # an offset after a register or a post-modify: printed with its sign
                    op = op.replace("VGImm<", "VGOff<")
                    holes[h] = (op, lit)
                out.append(lit if lit is not None else f"${{h{h}}}")
                h += 1
            elif c == "$":
                out.append("$$")
            elif c == ",":
                out.append(", ")
            else:
                out.append(c)
        body = "".join(out)
        asm = spelling(f) + (" " + body if body else "")
        # destination
        stem, sfx = split_mnemonic(spelling(f))
        regs = [i for i, (op, _) in enumerate(holes)
                if op and not op.startswith(("VGImm", "VGEnum"))]
        outs, ins, tied = [], [op for op, _ in holes if op], None
        if sk.startswith("[%]") and len(sk) > 3 and regs and regs[0] == 0:
            # post-modify: the address register is written back
            d = holes[0][0]
            cls = d.split(":")[0]
            outs = [d.replace("$h0", "$h0wb")]
            ins = [d] + [op for op, _ in holes[1:] if op]
            tied = "$h0wb = $h0"
        elif stem == "xtrm":
            # xtrm aU, gX / xtrm aU / xtrm gX: every register operand is a result, none is read
            outs = [op for op, _ in holes if op]
            ins = []
        elif (f["family"] in "SDBCA" and not sk.startswith("[") and regs and regs[0] == 0
                and stem not in NODEF and not (sfx and sfx[0].startswith("vra"))):
            d = holes[0][0]
            ins = [op for op, _ in holes[1:] if op]
            outs = [d]
            if len(regs) == 1 and stem not in PURE:
                cls = d.split(":")[0]
                ins = [f"{cls}:$h0in"] + ins
                tied = "$h0 = $h0in"
        return (outs, ins, asm, tied), None

    def name(self, f: dict) -> str:
        base = re.sub(r"[^A-Za-z0-9]+", "_", f"{f['mnemonic']}_{f['sig'] or 'n'}").strip("_")
        n = f"VG_{f['family']}_{base}"
        k = self.names.get(n, 0)
        self.names[n] = k + 1
        return n if k == 0 else f"{n}_{k}"

    def render(self, source: str) -> str:
        recs = []
        for f in self.forms:
            r, why = self.form(f)
            if r is None:
                self.skipped.append(f"{f['family']} {f['key']}: {why}")
                continue
            outs, ins, asm, tied = r
            tc = tclass(f, self.au, self.sau)
            nm = self.name(f)
            line = (f"def {nm} : VGForm<\"{f['family']}\", \"{f['key']}\", \"{f['ctx']}\",\n"
                    f"    (outs {', '.join(outs)}), (ins {', '.join(ins)}),\n"
                    f"    \"{asm}\">, VGT_{tc}")
            line += f" {{ let Constraints = \"{tied}\"; }}" if tied else ";"
            recs.append(line)
        head = [
            "//===-- VSPAGenForms.td - GENERATED, do not edit --------------------------===//",
            "//",
            "// Generated by vspa-tools/encoding/gen_td.py from",
            "//   encoding/vspa2_insns.json, encoding/enums.json, VspaModel/Timing/Classify.lean",
            f"// Source: vspa-tools {source}",
            "// Regenerate: python3 -I <vspa-tools>/encoding/gen_td.py VSPAGenForms.td",
            f"// Forms: {len(recs)} records, {len(self.skipped)} left out (listed at the end).",
            f"// Timing classes from Classify.lean: auStems {self.au}, sauStems {self.sau}.",
            "//",
            "//===----------------------------------------------------------------------===//",
            "",
            "// Enumeration operands: value -> spelling (VSPAInstPrinter::printVGEnum<T>).",
        ]
        enums = []
        for key, t in sorted(self.tables.items(), key=lambda kv: kv[1]):
            enums.append(f"def VGEnum{t} : VGEnumOp<{t}>;")
            for v, n in key:
                enums.append(f"def : VGEnumEntry<{t}, {v}, \"{n}\">;")
        rcs = ["", "// Register fields that take a proper subset of the g or a registers."]
        for key, nm in self.regclasses.items():
            rcs.append(f"def {nm} : RegisterClass<\"VSPA\", [i32], 32, "
                       f"(add {', '.join(n.upper() for n in key)})>;")
        tail = ["", "// Left out:"] + [f"//   {s}" for s in self.skipped]
        return "\n".join(head + enums + rcs + [""] + recs + tail) + "\n"


def source_rev() -> str:
    try:
        rev = subprocess.run(["git", "-C", str(MODEL), "rev-parse", "--short=9", "HEAD"],
                             capture_output=True, text=True, check=True).stdout.strip()
        dirty = subprocess.run(["git", "-C", str(MODEL), "status", "--porcelain", "--",
                                str(FORMS), str(ENUMS), str(CLASSIFY)],
                               capture_output=True, text=True, check=True).stdout.strip()
        return rev + (" (inputs modified)" if dirty else "")
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__.split("\n\n")[1])
        return 2
    g = Gen()
    Path(sys.argv[1]).write_text(g.render(source_rev()))
    print(f"{sys.argv[1]}: {len(g.forms) - len(g.skipped)} forms, {len(g.tables)} enum tables, "
          f"{len(g.skipped)} left out")
    return 0


if __name__ == "__main__":
    sys.exit(main())
