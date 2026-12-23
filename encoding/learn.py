"""Operand sweeps: for every corpus micro-op shape, vary each operand (registers over their whole
class, immediates over bit boundaries, keywords over every keyword seen at that place) and probe
vspa2-as with the op alone and next to family-pinning partners (contexts.PARTNERS).

Writes work/learn_raw.json: {shape_key: {"rep": op, "holes": [...], "variants": [[hole, value, op]]}}."""
from __future__ import annotations

import collections
import random
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import contexts  # noqa: E402
import inventory  # noqa: E402
import lex  # noqa: E402
import probe  # noqa: E402

NUMS = sorted({0, 1, 2, 3, -1, -2, -3} | {1 << k for k in range(2, 34)} | {-(1 << k) for k in range(1, 34)}
              | {(1 << k) - 1 for k in range(2, 34)} | {(1 << k) + 1 for k in range(2, 34)}
              | {-(1 << k) - 1 for k in range(2, 34)} | {0x55555555, 0x2AAAAAAA, 0x1234567}
              | {s * (random.Random(L * 7 + s).getrandbits(L) | 1) for L in range(3, 33, 2) for s in (1, -1)}
              | {s * random.Random(L * 13 + s + 5).getrandbits(L) for L in range(4, 33) for s in (1, -1)}
              | {64 * k for k in range(-300, 300, 7)}
              # the ends of 9-bit fields scaled by 64 (the grid above stops at 253*64)
              | {64 * k for k in (-257, -256, -255, 254, 255, 256)}
              # every bit alone in the numbers that only an unsigned 16-bit field takes: `div gX, n` and
              # others have a signed and an unsigned layout
              | {(1 << 15) + (1 << k) for k in range(15)})
REGSET = {"ag": lex.GREG + lex.AREG + ["sp"], "R": lex.RROW, "r": lex.RPTR, "S": lex.SSRC}


def labels() -> set[str]:
    return set((HERE / "work" / "labels.txt").read_text().split())


def sig_of(lx) -> str:
    return ".".join(lex.REGCLASS[v] if k == "reg" else ("p" if k == "p" else "num" if k == "sym" else k)
                    for k, v in lx)


def shape_key(op: str):
    mn, args = lex.split_op(op)
    lx = lex.lex(args)
    return f"{mn.lower()}|{lex.skeleton(lx)}|{sig_of(lx)}", mn, lx


ENUMS = [{w.lower() for w in v} for v in json.loads((HERE / "enums.json").read_text()).values()]


def keywords_by_place(inst) -> dict:
    """Keywords to try at (mnemonic, keyword index): every keyword the corpus uses there, widened to
    the whole ISA enumeration (enums.json) it belongs to."""
    kw = collections.defaultdict(set)
    for v in inst.values():
        for op in v:
            mn, args = lex.split_op(op)
            ids = [x for x in lex.lex(args) if x[0] == "id"]
            for j, (_k, name) in enumerate(ids):
                kw[(mn.lower(), j)].add(name.lower())
    for k, names in kw.items():
        for e in ENUMS:
            if names & e:
                names |= e
    return kw


def variants(mn: str, lx, kw):
    out = []
    holes = []
    idn = 0
    # register groups rN:rM (pairs) and rN:rM:rK:rL (quads, `mv.q` / `fill.q`): vspa2-as takes
    # only consecutive registers, so all members are varied together
    group = {}
    i = 0
    while i < len(lx):
        j = i
        while j + 2 < len(lx) and lx[j][0] == "reg" and lx[j + 1] == ("p", ":") and lx[j + 2][0] == "reg":
            j += 2
        if j > i:
            for m in range(i, j + 1, 2):
                group[m] = list(range(i, j + 1, 2))
            i = j + 1
        else:
            i += 1
    for i, (k, v) in enumerate(lx):
        if k == "reg" and i in group:
            mem = group[i]
            holes.append({"i": i, "kind": "reg", "base": v})
            names = REGSET[lex.REGCLASS[v]]
            for s in range(len(names) - len(mem) + 1):
                run = names[s:s + len(mem)]
                if any(r[0] != run[0][0] for r in run):
                    continue
                y = list(lx)
                for m, r in zip(mem, run):
                    y[m] = ("reg", r)
                out.append((len(holes) - 1, run[mem.index(i)], f"{mn} {lex.render(y)}".strip()))
            continue
        if k == "reg":
            vals = REGSET[lex.REGCLASS[v]]
            holes.append({"i": i, "kind": "reg", "base": v})
            vk = "reg"
        elif k in ("num", "sym"):
            b = v if k == "num" else 0
            vals = sorted(set(NUMS) | {b ^ (1 << j) for j in range(33)})
            holes.append({"i": i, "kind": "num", "base": v if k == "num" else 0})
            vk = "num"
        elif k == "id":
            vals = sorted(kw[(mn.lower(), idn)])
            holes.append({"i": i, "kind": "id", "base": v.lower()})
            idn += 1
            vk = "id"
        else:
            continue
        for val in vals:
            y = list(lx)
            y[i] = (vk, val)
            out.append((len(holes) - 1, val, f"{mn} {lex.render(y)}".strip()))
    return holes, out


SPELL: dict = {}   # mnemonic in lower case -> as the sweeps and the tables spell it


def add_sweep(raw, key, mn, lx, kw, orig):
    mn = SPELL.get(mn.lower(), mn)
    lx = [("num", 0) if k == "sym" else (k, v2.lower() if k == "id" else v2) for k, v2 in lx]
    rep = f"{mn} {lex.render(lx)}".strip()
    ent = raw.setdefault(key, {"orig": orig, "sweeps": []})
    if any(sw["rep"] == rep for sw in ent["sweeps"]):
        return []
    holes, vs = variants(mn, lx, kw)
    ent["sweeps"].append({"rep": rep, "holes": holes, "variants": vs})
    out = []
    for c in list(contexts.PARTNERS):
        out.append(contexts.bundle(rep, c))
        out += [contexts.bundle(x[2], c) for x in vs] if c in ("alone", "B", "PS") else []
    return out


def main():
    import analyze
    inst = inventory.collect()
    kw = keywords_by_place(inst)
    # vspa2-as ignores the case of a mnemonic, the kernels write both `set.vraptr` and `set.VRAptr`: take
    # the spelling with the most capitals, whatever the order of the files (one kernel has `set.Rot`)
    for mn in {shape_key(op)[1] for v in inst.values() for op in v}:
        SPELL[mn.lower()] = max(SPELL.get(mn.lower(), mn), mn, key=lambda m: (sum(map(str.isupper, m)), m))
    SPELL["set.rot"] = "set.rot"
    raw = {}
    bundles = []
    seen = set()
    for v in inst.values():
        for op in v:
            key, mn, lx = shape_key(op)
            sub = tuple(x[1][0] if x[1] != "sp" else "sp" for x in lx if x[0] == "reg")   # g/a/sp per hole
            if (key, sub) in seen:
                continue
            seen.add((key, sub))
            bundles += add_sweep(raw, key, mn, lx, kw, op)
    print(len(raw), "shapes,", len(bundles), "bundles", flush=True)
    probe.run(bundles)
    for rnd in range(8):     # re-sweep around one exemplar of every form the first sweep only touched
        ex = analyze.exemplars(raw)
        bundles = []
        for key, op in ex:
            _k, mn, lx = shape_key(op)
            bundles += add_sweep(raw, key, mn, lx, kw, raw[key]["orig"])
        print(f"round {rnd + 2}: {len(ex)} exemplars, {len(bundles)} bundles", flush=True)
        if bundles:
            probe.run(bundles)
        # corpus ops that no learned form encodes (another keyword slot or register pattern of an
        # already swept shape): sweep around each of them
        if not bundles:
            import encode
            pc = json.loads((HERE / "work" / "probe_cache.json").read_text())
            enc = encode.Encoder(analyze.build_forms(raw, pc))
            for v in inst.values():
                for op in v:
                    if not enc.candidates(op):
                        key, mn, lx = shape_key(op)
                        bundles += add_sweep(raw, key, mn, lx, kw, op)
            print(f"round {rnd + 2}: corpus ops without a form -> {len(bundles)} bundles", flush=True)
            if not bundles:
                break
            probe.run(bundles)
    (HERE / "work" / "learn_raw.json").write_text(json.dumps(raw))


if __name__ == "__main__":
    main()
