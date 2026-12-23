"""Generate the Lean target description VspaModel/Target/Data.lean from the learned forms
(vspa2_insns.json, ippu_insns.json), keywords.txt and the lexer's register classes.

    python3 -I encoding/gen_lean.py

Forms with the same family, opcode bits and field positions become one `Record` (an encoding);
every form stays an `AsmForm` (a spelling) that points to its record. Records are ordered so that
as many as possible are *canonical*: no earlier record of the family can produce the same code
(checked again in Lean, `Encode.canonical`)."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ippu  # noqa: E402
import lex  # noqa: E402

OUT = HERE.parent / "VspaModel" / "Target" / "Data.lean"
WIDTH = {"A": 19, "B": 17, "C": 36, "S": 29, "D": 58, "V": 22, "Z": 2, "X": 1, "I": 32}


def bits(m: int) -> list[int]:
    return [i for i in range(m.bit_length()) if m >> i & 1]


def gather(pos: list[int], w: int) -> int:
    return sum(((w >> p) & 1) << i for i, p in enumerate(pos))


def field_pos(fd) -> list[int]:
    if fd["kind"] == "num":
        if "pos" in fd:
            return list(fd["pos"])
        if all(m == 0 for m in fd["bitmasks"]):
            return []
        raise ValueError("non-positional field")
    return bits(fd["mask"])


def flags(mns: set[str], family: str) -> dict:
    base = {m.split(".")[0] for m in mns}
    br = bool(base & {"jmp", "jsr", "rts", "loop_break", "swi"})
    ld = any(b.startswith(("ld", "pop")) for b in base)
    st = any(b.startswith(("st", "push", "fill")) for b in base)
    return {"isBranch": br, "mayLoad": ld, "mayStore": st}


def build():
    forms = json.loads((HERE / "vspa2_insns.json").read_text())
    iforms = json.loads((HERE / "ippu_insns.json").read_text())
    recs: dict = {}
    spell = []
    for f in forms + iforms:
        # record fields: one per distinct mask (register pairs write the same field twice)
        fl = []
        for fd in f["fields"]:
            p = field_pos(fd)
            if p and p not in fl:
                fl.append(p)
        fl.sort(key=lambda p: (min(p), p))
        # bits a number field sets outside its positions (the mode bit of a split field, e.g.
        # set.xtrm N >= 64) are opcode bits of this spelling
        fixed = f["fixed"]
        for fd in f["fields"]:
            if fd["kind"] == "num":
                fixed |= fd["zero"] & ~sum(1 << p for p in field_pos(fd))
        key = (f["family"], fixed, json.dumps(fl))
        r = recs.setdefault(key, {"family": f["family"], "fixed": fixed, "fields": fl,
                                  "allowed": [set() for _ in fl], "free": [False] * len(fl),
                                  "mns": set(), "marks": bool(f.get("marks_previous")), "first": f})
        r["mns"].add(f["mnemonic"].lower())
        ops = []
        nholes = 1 + max([fd["hole"] for fd in f["fields"] if "hole" in fd]
                         + [h for fd in f["fields"] for h in fd.get("holes", [])] + [-1])
        for h in range(nholes):
            fds = [fd for fd in f["fields"] if fd.get("hole") == h or h in fd.get("holes", [])]
            if not fds:
                ops.append(("ignore",))
                continue
            fd = fds[0]
            p = field_pos(fd)
            k = fl.index(p) if p else None
            if fd["kind"] in ("reg", "id"):
                ent = {n: gather(p, c) for n, c in fd["table"].items()}
                if k is not None:
                    r["allowed"][k] |= set(ent.values())
                ops.append(("table", k, ent))
            elif fd["kind"] == "regset":
                if k is not None:
                    r["free"][k] = True
                ops.append(("regset", k, {n: gather(p, b) for n, b in fd["bits"].items()}))
            else:
                if k is not None:
                    r["free"][k] = True
                ops.append(("num", k, fd["xform"] == "log2", fd["step"], fd.get("offset", 0), fd["min"], fd["max"],
                            gather(p, fd["zero"])))
        symw = [sum(fd.get("width", 0) + fd.get("step", 0) for fd in f["fields"] if fd.get("hole") == h)
                for h in range(nholes)]
        span = sum(fd["max"] - fd["min"] for fd in f["fields"] if fd["kind"] == "num" and "min" in fd)
        spec = sum(len(fd["table"]) for fd in f["fields"] if "table" in fd)
        spell.append({"f": f, "key": key, "ops": ops, "symw": symw, "span": span, "spec": spec})
    return recs, spell


def disjoint(a, b) -> bool:
    """No values make records a and b (same family) produce the same code (sufficient check, the
    one Encode.Record.disjointB decides in Lean)."""
    full = (1 << WIDTH[a["family"]]) - 1
    ma = sum(1 << p for fl in a["fields"] for p in fl)
    mb = sum(1 << p for fl in b["fields"] for p in fl)
    if (a["fixed"] ^ b["fixed"]) & full & ~ma & ~mb:
        return True
    for x, y in ((a, b), (b, a)):
        my = sum(1 << p for fl in y["fields"] for p in fl)
        for fl, al in zip(x["fields"], x["allowed_l"]):
            m = sum(1 << p for p in fl)
            if al is not None and not (m & my) and gather(fl, y["fixed"]) not in al:
                return True
    return False


def order(recs):
    rl = list(recs.values())
    for r in rl:
        r["allowed_l"] = [None if fr else sorted(al) for al, fr in zip(r["allowed"], r["free"])]
    # specific encodings (more opcode bits) first: they are the ones a general one would shadow
    rl.sort(key=lambda r: (r["family"], -bin(((1 << WIDTH[r["family"]]) - 1)
                                             & ~sum(1 << p for fl in r["fields"] for p in fl)).count("1"),
                           r["fixed"], json.dumps(r["fields"])))
    canon = 0
    for i, r in enumerate(rl):
        r["canonical"] = all(disjoint(q, r) for q in rl[:i] if q["family"] == r["family"])
        canon += r["canonical"]
    return rl, canon


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_list(xs) -> str:
    return "[" + ", ".join(xs) + "]"


def ident(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", s)


def main():
    recs, spell = build()
    rl, canon = order(recs)
    index = {}
    for i, r in enumerate(rl):
        index[(r["family"], r["fixed"], json.dumps(r["fields"]))] = i
    names = {}
    for i, r in enumerate(rl):
        mn = sorted(r["mns"])[0]
        n = f"{r['family']}_{ident(mn)}"
        names[n] = names.get(n, -1) + 1
        r["name"] = f"{n}_{names[n]}"
    tables: dict[str, str] = {}

    def table(ent: dict) -> str:
        body = lean_list(f"({lean_str(k)}, {v})" for k, v in sorted(ent.items(), key=lambda kv: (kv[1], kv[0])))
        if body not in tables:
            tables[body] = f"tab{len(tables)}"
        return tables[body]

    out_rec = []
    for r in rl:
        fl = ", ".join(
            "{ pos := " + lean_list(str(p) for p in f) + (", allowed := some " + lean_list(str(x) for x in al)
                                                         if al is not None else "") + " }"
            for f, al in zip(r["fields"], r["allowed_l"]))
        fg = flags(r["mns"], r["family"])
        extra = "".join(f", {k} := true" for k, v in fg.items() if v)
        if r["marks"]:
            extra += ", marksPrevious := true"
        out_rec.append(f"  {{ name := {lean_str(r['name'])}, family := .{r['family']}, fixed := {r['fixed']},\n"
                       f"    fields := [{fl}]{extra} }}")
    out_asm = []
    for s in spell:
        f = s["f"]
        ops = []
        for o in s["ops"]:
            if o[0] == "ignore":
                ops.append(".ignore")
            elif o[0] in ("table", "regset"):
                k = "none" if o[1] is None else f"(some {o[1]})"
                ops.append(f".{o[0]} {k} {table(o[2])}")
            else:
                _t, k, lg, st, off, lo, hi, xc = o
                ks = "none" if k is None else f"(some {k})"
                ops.append(f".num {ks} {'true' if lg else 'false'} {st} ({off}) ({lo}) ({hi}) {xc}")
        combos = ""
        if "combos" in f:
            c = f["combos"]
            combos = (", combos := some (" + lean_list(str(h) for h in c["holes"]) + ", "
                      + lean_list(lean_list(lean_str(x) for x in t) for t in c["allowed"]) + ")")
        out_asm.append(f"  {{ mnemonic := {lean_str(f['mnemonic'])}, skeleton := {lean_str(f['skeleton'])}, "
                       f"sig := {lean_str(f['sig'])}, record := {index[s['key']]},\n"
                       f"    operands := {lean_list(ops)}{combos},\n"
                       f"    symWidth := {lean_list(str(x) for x in s['symw'])}, span := {s['span']}, "
                       f"specificity := {s['spec']} }}")
    # register classes of the lexers (for `sig` and `combos`)
    vregs = sorted(lex.REGS, key=str.lower)
    regcls = [(r, lex.REGCLASS[r]) for r in vregs]
    sub = [(r, "sp" if r == "sp" else r[0] if lex.REGCLASS[r] == "ag" else lex.REGCLASS[r]) for r in vregs]
    kws = sorted(lex.KEYWORDS)
    ikws = sorted(ippu.KEYWORD_GUESS | {k for f in json.loads((HERE / "ippu_insns.json").read_text())
                                        for fd in f["fields"] if fd["kind"] == "id" for k in fd["table"]})
    L = []
    L.append("/- GENERATED by encoding/gen_lean.py from encoding/vspa2_insns.json and encoding/ippu_insns.json.")
    L.append("   Do not edit; regenerate. -/")
    L.append("import VspaModel.Target.Types\n\nnamespace Vspa.Target\n\nset_option maxRecDepth 100000\n")
    for body, n in tables.items():
        L.append(f"def {n} : List (String × Nat) :=\n  {body}\n")
    chunk = 40
    nparts = (len(out_rec) + chunk - 1) // chunk
    for k in range(nparts):
        L.append(f"def records{k} : List Record := [\n" + ",\n".join(out_rec[k * chunk:(k + 1) * chunk]) + "]\n")
    L.append("/-- All encodings, in decoder order (specific before general). -/")
    L.append("def records : Array Record := (" + " ++ ".join(f"records{k}" for k in range(nparts)) + ").toArray\n")
    nparts2 = (len(out_asm) + chunk - 1) // chunk
    for k in range(nparts2):
        L.append(f"def asmForms{k} : List AsmForm := [\n" + ",\n".join(out_asm[k * chunk:(k + 1) * chunk]) + "]\n")
    L.append("/-- All assembler spellings, in the candidate order of encoding/asm.py. -/")
    L.append("def asmForms : Array AsmForm := (" + " ++ ".join(f"asmForms{k}" for k in range(nparts2)) + ").toArray\n")
    L.append(f"/-- Records the decoder round-trips exactly ({canon} of {len(rl)}; the rest are aliases). -/")
    L.append("def canonicalRecords : List Nat := " + lean_list(str(i) for i, r in enumerate(rl) if r["canonical"]) + "\n")
    L.append("/-- VCPU registers and their lexer class (`ag`, `R`, `r`, `S`) and constraint subclass. -/")
    L.append("def vcpuRegs : List (String × String × String) := " +
             lean_list(f"({lean_str(r)}, {lean_str(c)}, {lean_str(s)})" for (r, c), (_r, s) in zip(regcls, sub)) + "\n")
    L.append("/-- IPPU registers and their class. -/")
    L.append("def ippuRegs : List (String × String) := " +
             lean_list(f"({lean_str(r)}, {lean_str(c)})" for r, c in sorted(ippu.REGCLASS.items())) + "\n")
    L.append("/-- Words the VCPU operand lexer treats as keywords, not symbols (lower case). -/")
    L.append("def vcpuKeywords : List String := " + lean_list(lean_str(k) for k in kws) + "\n")
    L.append("/-- IPPU keywords (lower case). -/")
    L.append("def ippuKeywords : List String := " + lean_list(lean_str(k) for k in ikws) + "\n")
    L.append("end Vspa.Target\n")
    OUT.write_text("\n".join(L))
    print(f"{len(rl)} records ({canon} canonical), {len(spell)} spellings, {len(tables)} tables -> {OUT.name}")


if __name__ == "__main__":
    main()
