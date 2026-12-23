"""Derive encoding forms from the operand sweeps (work/learn_raw.json) and the words vspa2-as gave for
them (work/probe_cache.json). Nothing else goes in.

A form = one source shape (mnemonic, operand skeleton, register classes) placed in one family,
with the family-local fixed code and one field per operand hole:
  reg / id holes: table name -> code (bits under the field mask);
  num / sym holes: value bit i -> family-local bit pos[i] (two's complement, `signed`),
                   plus the accepted range and the step (lowest accepted bit).
Writes vspa2_insns.json and prints a summary of what could not be explained."""
from __future__ import annotations

import collections
import functools
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import contexts as C  # noqa: E402
import lex  # noqa: E402

FAMLO = {"A": 24, "B": 43, "C": 24, "S": 31, "Slo": 2, "Shi": 31, "D": 2, "V": 2, "Z": 0, "X": 60}
FAMW = {"A": 19, "B": 17, "C": 36, "S": 29, "Slo": 29, "Shi": 29, "D": 58, "V": 22, "Z": 2, "X": 1}


def family(w: int, ctx: str):
    """(format, family, family-local code) of the op in word w. Family "?" is an F1 word whose op has
    an all-zero code: the word does not tell which family it is (`groups_of` decides)."""
    f, touched, bits = C.placement(w, ctx)
    t = [x for x in touched if x not in ("Z", "X")] or [x for x in touched]
    if len(t) == 1:
        fam = t[0]
    elif not t:
        fam = {"HW": "Slo", "F2": "C", "F4": "D", "F3": "S"}.get(f)
        if fam is None:
            return f, "?", 0
    else:
        return f, None, None
    if fam == "Slo" and f != "HW":
        return f, None, None
    if fam in ("S", "Shi") and f == "HW":
        fam = "Shi"
    fam_n = "S" if fam in ("Slo", "Shi") else fam
    c = (bits >> FAMLO[fam]) & ((1 << FAMW[fam]) - 1)
    return f, fam_n, c


def bitpos(x: int) -> list[int]:
    return [i for i in range(x.bit_length()) if x >> i & 1]


def gf2_affine(samples: list[tuple[int, int]], nfeat: int):
    """Solve code = A0 ^ XOR_k (x_k * A_k) over GF(2) for samples (x, code). Returns [A0, A_0..A_{n-1}]
    or None when inconsistent or underdetermined."""
    rows = [((x << 1) | 1, c) for x, c in samples]    # feature 0 = constant
    n = nfeat + 1
    piv = {}
    for x, c in rows:
        for k in range(n):
            if not (x >> k & 1):
                continue
            if k in piv:
                px, pc = piv[k]
                x ^= px
                c ^= pc
            else:
                piv[k] = (x, c)
                break
        else:
            if c:
                return None
    if 0 not in piv:
        return None
    sol = [0] * n          # features never varied independently (constant over the form) stay 0
    for k in sorted(piv, reverse=True):
        x, c = piv[k]
        for j in range(k + 1, n):
            if x >> j & 1:
                c ^= sol[j]
        sol[k] = c
    return sol


def derive_num(rows):
    """rows [(value, code)] of one immediate hole. Returns field dict."""
    # values outside the 32-bit window wrap in vspa2-as in ways that do not inform the form's range
    vals = {v: c for v, c in rows if -(1 << 31) <= v < (1 << 32)}
    if not vals:
        return {"kind": "num", "linear": False, "mask": 0, "seen": []}
    signed = any(v < 0 for v in vals)
    best = None
    xforms = [("id", 0), ("id", 1)]
    if all(v > 0 and v & (v - 1) == 0 for v in vals):
        # fft sizes and the like are stored as log2; with >= 3 accepted values, all powers of two,
        # the non-powers in between were rejected, so log2 is the legal reading
        xforms = [("log2", 0)] + xforms if len(vals) >= 3 else xforms + [("log2", 0)]
    for xf, off in xforms:                  # some counts are stored minus one
        # value -> x (= v or log2 v) -> u = x / 2^step - off, stored in w bits
        tv = {(v.bit_length() - 1 if xf == "log2" else v): c for v, c in vals.items()}
        nz = [x for x in tv if x != 0]
        smax = min(((x & -x).bit_length() - 1 for x in nz), default=0)
        for step in range(min(smax, 12), -1, -1):     # scaled immediates: largest common power of 2
            for w in range(1, 37):
                smp = [((((x >> step) - off) & ((1 << w) - 1)), c) for x, c in tv.items()]
                xs = {x for x, _ in smp}
                if len(xs) < len(smp) and len(set(smp)) != len(xs):
                    continue      # two values alias at this width but encode differently
                sol = gf2_affine(smp, w)
                if sol is not None:
                    best = (step, w, sol, off, xf)
                    break
            if best:
                break
        if best:
            break
    if best is None:
        return {"kind": "num", "linear": False, "mask": 0, "seen": sorted(vals)}
    step, w, sol, off, xf = best
    masks = sol[1:]
    mask = 0
    for m in masks:
        mask |= m
    pos = [bitpos(m)[0] if len(bitpos(m)) == 1 else None for m in masks]
    fd = {"kind": "num", "linear": True, "xform": xf, "offset": off, "step": step, "width": w, "signed": signed,
          "min": min(vals), "max": max(vals), "mask": mask, "zero": sol[0] & mask}
    if all(p is not None for p in pos):
        fd["pos"] = pos
    else:
        fd["bitmasks"] = masks
    return fd


def derive_num_split(rows):
    """A field that is not one affine map: try two sub-ranges told apart by one code bit
    (e.g. set.xtrm N: log2(N) for N <= 32, N/32-1 with a mode bit for N >= 64)."""
    fd = derive_num(rows)
    if fd.get("linear"):
        return [fd]
    vals = [(v, c) for v, c in rows if -(1 << 31) <= v < (1 << 32)]
    allm = 0
    for _v, c in vals:
        allm |= c ^ vals[0][1]
    for b in bitpos(allm):
        r0 = [(v, c) for v, c in vals if not c >> b & 1]
        r1 = [(v, c) for v, c in vals if c >> b & 1]
        if len(r0) < 2 or len(r1) < 2:
            continue
        f0, f1 = derive_num(r0), derive_num(r1)
        if f0.get("linear") and f1.get("linear") and (f0["max"] < f1["min"] or f1["max"] < f0["min"]):
            for f in (f0, f1):
                f["mask"] |= allm
                f["zero"] = [c for v, c in (r0 if f is f0 else r1)][0] & allm
                # recompute zero = code at u=0 within allm: take it from the affine solution
            f0["zero"], f1["zero"] = _zero(r0, f0, allm), _zero(r1, f1, allm)
            return [f0, f1]
    return [fd]


def _zero(rows, fd, allm):
    v, c = rows[0]
    x = (v.bit_length() - 1) if fd["xform"] == "log2" else v
    u = ((x >> fd["step"]) - fd["offset"]) & ((1 << fd["width"]) - 1)
    bits = c & allm
    if "pos" in fd:
        for i, q in enumerate(fd["pos"]):
            if u >> i & 1:
                bits ^= 1 << q
    else:
        for i, m in enumerate(fd["bitmasks"]):
            if u >> i & 1:
                bits ^= m
    return bits


def reg_exceptions(rows, base, base_v) -> set:
    """Register values that do not fit the hole's field: they alone flip a bit that is constant over
    all other registers (e.g. sp selecting another sub-opcode or a wider offset). Such a value gets
    its own form (a sweep based at it); the field of the regular registers stays clean."""
    tab = {str(v): c for v, c in rows}
    tab.setdefault(str(base_v), base)
    if len(tab) < 4:
        return set()
    mask = 0
    for c in tab.values():
        mask |= c ^ base
    exc = set()
    for b in bitpos(mask):
        ones = {v for v, c in tab.items() if c >> b & 1}
        zeros = set(tab) - ones
        mino = ones if len(ones) < len(zeros) else zeros
        if len(mino) == 1:
            exc |= mino
    return exc


SUBCLASS_EXTRA: dict[str, str] = {}     # other register files (IPPU) register their classes here


def subclass(reg: str) -> str:
    """Register subclass used in form constraints: g (g0-g11), a (a0-a19), sp, or the lexer class."""
    if reg in SUBCLASS_EXTRA:
        return SUBCLASS_EXTRA[reg]
    if reg == "sp":
        return "sp"
    if lex.REGCLASS.get(reg) == "ag":
        return reg[0]
    return lex.REGCLASS.get(reg, reg)


def regset(group, holes, base):
    """Register lists (pushm g8, g9, g10): every listed register sets its own bit, in any order.
    Detected when all register holes (>= 2) change exactly two bits per variant (base reg out,
    new reg in). Returns a field {"kind": "regset", "holes": [...], "bits": {reg: bit}} or None."""
    rh = [i for i, h in enumerate(holes) if h["kind"] == "reg"]
    bits = {}
    members = []
    for hi in rh:
        xs = [c ^ base for h, v, c in group if h == hi]
        xs = [x for x in xs if x]
        if len(xs) < 2 or any(bin(x).count("1") != 2 for x in xs):
            continue
        common = xs[0]
        for x in xs:
            common &= x
        if bin(common).count("1") != 1:
            continue
        hb = {str(holes[hi]["base"]): common}
        for h, v, c in group:
            if h == hi and c != base:
                hb[str(v)] = (c ^ base) & ~common
        if any(bits.get(k, b) != b for k, b in hb.items()):
            return None
        bits.update(hb)
        members.append(hi)
    if len(members) < 2:
        return None
    rh = members
    mask = 0
    for b in bits.values():
        mask |= b
    return {"kind": "regset", "holes": rh, "mask": mask, "bits": bits}


def derive(group, holes):
    """group: list of (hole, value, code) incl. the base (hole None). Returns a form dict or None."""
    base = [c for h, v, c in group if h is None]
    if not base:
        return []
    base = base[0]
    fields = []
    allmask = 0
    rs = regset(group, holes, base)
    if rs:
        fields.append(rs)
        allmask |= rs["mask"]
    for hi, hole in enumerate(holes):
        rows = [(v, c) for h, v, c in group if h == hi]
        if rs and hi in rs["holes"]:
            continue
        if hole["kind"] == "reg":
            exc = reg_exceptions(rows, base, hole["base"])
            if str(hole["base"]) in exc:
                rows = []
            else:
                rows = [(v, c) for v, c in rows if str(v) not in exc]
        if hole["kind"] in ("reg", "id"):
            mask = 0
            for v, c in rows:
                mask |= c ^ base
            tab = {str(v): c & mask for v, c in rows}
            tab.setdefault(str(hole["base"]), base & mask)
            fields.append({"hole": hi, "kind": hole["kind"], "mask": mask, "table": tab})
            allmask |= mask
        else:
            rows.append((hole["base"], base))
            fds = derive_num_split(rows)
            for fd in fds:
                fd["hole"] = hi
            fields.append(fds if len(fds) > 1 else fds[0])
            allmask |= max(fd["mask"] for fd in fds)
    # register-class combinations seen accepted (base and one-hole variants): a form only encodes
    # these (e.g. mvS needs an a-register on one side; g,g is another instruction)
    rh = [i for i, h in enumerate(holes) if h["kind"] == "reg" and not (rs and i in rs["holes"])]
    combos = set()
    if rh:
        kept = {}
        for f in fields:
            for fd in (f if isinstance(f, list) else [f]):
                if fd.get("kind") == "reg":
                    kept[fd["hole"]] = set(fd["table"])
        for h, v, c in group:
            vals = [str(holes[i]["base"]) if i != h else str(v) for i in rh]
            if all(x in kept.get(i, {x}) for i, x in zip(rh, vals)):
                combos.add(tuple(subclass(x) for x in vals))
    # one form per alternative of a split field
    out = [[]]
    for f in fields:
        alts = f if isinstance(f, list) else [f]
        out = [o + [a] for o in out for a in alts]
    extra = {"combos": {"holes": rh, "allowed": sorted(combos)}} if rh else {}
    return [{"fixed": base & ~allmask, "fields": fs, **extra} for fs in out]


def rows_of(sw, pc, ctx) -> dict:
    """The accepted words of a sweep: (format, family) -> [(hole, value, code, op)], hole None for the
    sweep's own op."""
    out = collections.defaultdict(list)
    zero = []
    for h, v, op in [(None, None, sw["rep"])] + [tuple(v) for v in sw["variants"]]:
        r = pc.get(C.bundle(op, ctx))
        if not r or not r["ok"] or len(r["w"]) != 1:
            continue
        f, fam, c = family(int(r["w"][0], 16), ctx)
        if fam == "?":
            zero.append((f, (h, v, c, op)))
        elif fam is not None:
            out[(f, fam)].append((h, v, c, op))
    # an op with an all-zero code is of the one F1 family the sweep's other ops are in; V if there is
    # none (nop, fnop, loop_end have no code at all)
    fams = {fam for f, fam in out if f == "F1" and fam in "ABV"}
    for f, row in zero:
        out[(f, fams.copy().pop() if len(fams) == 1 else "V")].append(row)
    return out


def unexplained(group, holes) -> int:
    """How many holes of the group show that it mixes two layouts (0: one layout). A number hole does when
    the code is not one affine map of the value that puts every value bit into at most one code bit;
    a register hole when a code bit only tells the g from the a registers: a field holds the register's
    number (g0-g11 are 0-11, a0-a19 are 12-31), so that bit chooses another instruction."""
    bad = 0
    base = [c for h, _v, c, _o in group if h is None]
    for hi, hole in enumerate(holes):
        rows = [(v, c) for h, v, c, _o in group if h == hi]
        if not rows:
            continue
        rows += [(hole["base"], c) for c in base]
        if hole["kind"] == "num":
            fd = derive_num(rows)
            bad += not fd["linear"] or any(m & (m - 1) for m in fd.get("bitmasks", ()))
        elif hole["kind"] == "reg":
            g = {c for v, c in rows if subclass(str(v)) == "g"}
            a = {c for v, c in rows if subclass(str(v)) == "a"}
            if len(g) > 1 and len(a) > 1:
                ones = [functools.reduce(int.__and__, x) for x in (g, a)]
                some = [functools.reduce(int.__or__, x) for x in (g, a)]
                bad += bool(ones[0] & ~some[1] | ones[1] & ~some[0])
    return bad


def sp_twins(groups) -> list:
    """(sweep, sweep based at sp, the numbers both asked for) for the register operands where sp is one of the field's registers,
    not an encoding of its own."""
    out = []
    for rows, holes, asked in groups:
        base = [r[2] for r in rows if r[0] is None]
        for hi, hole in enumerate(holes):
            if hole["kind"] != "reg" or not base or str(hole["base"]) == "sp":
                continue
            hr = [(v, c) for h, v, c, _o in rows if h == hi]
            if "sp" not in {str(v) for v, _c in hr} or "sp" in reg_exceptions(hr, base[0], hole["base"]):
                continue
            want = ["sp" if i == hi else subclass(str(x["base"])) if x["kind"] == "reg" else None
                    for i, x in enumerate(holes)]
            out += [(rows, r2, asked & a2) for r2, h2, a2 in groups if len(h2) == len(holes) and want ==
                    [subclass(str(x["base"])) if x["kind"] == "reg" else None for x in h2]]
    return out


def sp_conflicts(twins, m) -> int:
    """How often sp lacks numbers that the other registers of its field take within one layout
    (`cmp sp, -1` has only the long encoding, `cmp g0, -1` a short one too)."""
    bad = 0
    for a, b, asked in twins:
        va, vb = ({(h, v, c & m) for h, v, c, _o in rows if (h, v) in asked} for rows in (a, b))
        both = {(h, k) for h, _v, k in va} & {(h, k) for h, _v, k in vb}
        bad += len({(h, k) for h, _v, k in va - vb} & both)
    return bad


_modes: dict = {}


def mode_bits(sweeps, pc, ctx, g) -> int:
    """The code bits that tell the layouts of one shape and family apart, for all its sweeps together
    (a short and a scaled offset, a signed and an unsigned number): the bits that have to be equal for
    no hole to be left `unexplained`. Found by trying: the bit that leaves the fewest holes
    unexplained first, until none is left or no bit helps."""
    groups = [(rows, sw["holes"], {(h, v) for h, v, _op in sw["variants"] if isinstance(v, int)})
              for sw in sweeps if (rows := rows_of(sw, pc, ctx).get(g))]
    mask = 0

    def parts(m):
        for rows, holes, _asked in groups:
            by = collections.defaultdict(list)
            for r in rows:
                by[r[2] & m].append(r)
            for p in by.values():
                yield p, holes

    twins = sp_twins(groups)

    def count(m):
        return sum(unexplained(p, h) for p, h in parts(m)) + sp_conflicts(twins, m)

    bad = count(0)
    while bad:
        vary = 0
        for rows, _h, _asked in groups:
            for r in rows:
                vary |= r[2] ^ rows[0][2]
        best = min(((count(mask | 1 << b), -b) for b in bitpos(vary & ~mask)), default=(bad, 0))
        if best[0] >= bad:
            break
        bad, mask = best[0], mask | 1 << -best[1]
    return mask


def layouts(key, sweeps, pc, ctx):
    """(sweep, {(format, family, mode): rows}) for every sweep of a shape."""
    rs = [rows_of(sw, pc, ctx) for sw in sweeps]
    modes = {}
    for g in sorted({g for r in rs for g in r}):
        memo = (key, ctx, g, len(sweeps), sum(len(r.get(g, ())) for r in rs))
        if memo not in _modes:
            _modes[memo] = mode_bits(sweeps, pc, ctx, g)
        modes[g] = _modes[memo]
    for sw, r in zip(sweeps, rs):
        out = collections.defaultdict(list)
        for g, rows in r.items():
            for row in rows:
                out[g + (row[2] & modes[g],)].append(row)
        yield sw, out


def sp_sig(op: str) -> tuple:
    """Which register operands of op are sp: sp often selects its own encoding (other fields)."""
    _mn, args = lex.split_op(op)
    return tuple(v == "sp" for k, v in lex.lex(args) if k == "reg")


def exemplars(raw):
    """(key, op) for every (family, layout) group of a sweep that does not contain a sweep's rep."""
    pc = json.loads((HERE / "work" / "probe_cache.json").read_text())
    out = []
    for key, ent in raw.items():
        have = set()
        cand = {}
        for ctx in ("alone", "B", "PS"):
            for _sw, groups in layouts(key, ent["sweeps"], pc, ctx):
                for g, rows in groups.items():
                    for r in rows:
                        if r[0] is None:
                            have.add((ctx,) + g + (sp_sig(r[3]),))
                    # one exemplar per varied hole and sp pattern: the row whose value is smallest
                    for hh in {r[0] for r in rows if r[0] is not None}:
                        hr = [r for r in rows if r[0] == hh]
                        for sig in {sp_sig(r[3]) for r in hr}:
                            hs = [r for r in hr if sp_sig(r[3]) == sig]
                            best = min(hs, key=lambda r: (abs(r[1]) if isinstance(r[1], int) else 0, str(r[1])))
                            cand.setdefault((ctx,) + g + (sig, hh), best[3])
        for g, op in cand.items():
            if g[:-1] not in have:
                out.append((key, op))
        # registers that left their field (reg_exceptions): sweep again based at them, and, when
        # the base itself is the odd one, at a regular register
        for ctx in ("alone",):
            for sw, groups in layouts(key, ent["sweeps"], pc, ctx):
                for g, rows in groups.items():
                    b = [r for r in rows if r[0] is None]
                    if not b:
                        continue
                    for hi, hole in enumerate(sw["holes"]):
                        if hole["kind"] != "reg":
                            continue
                        hr = [(v, c) for h, v, c, _o in rows if h == hi]
                        exc = reg_exceptions(hr, b[0][2], hole["base"])
                        if not exc:
                            continue
                        if str(hole["base"]) in exc:
                            pick = [r for r in rows if r[0] == hi and str(r[1]) not in exc][:1]
                        else:
                            pick = [r for r in rows if r[0] == hi and str(r[1]) in exc]
                        out += [(key, r[3]) for r in pick]
    return out


def build_forms(raw, pc):
    forms = []
    for key, ent in raw.items():
        mn, rest = key.split("|", 1)
        sk, sig = rest.rsplit("|", 1)
        for ctx in ("alone", "B", "PS"):
            for sw, groups in layouts(key, ent["sweeps"], pc, ctx):
                for (f, fam, _mode), g in groups.items():
                    ds_ = derive([(h, v, c) for h, v, c, _o in g], sw["holes"])
                    for d in ds_ or []:
                        forms.append({"key": key, "mnemonic": mn, "skeleton": sk, "sig": sig, "ctx": ctx,
                                      "format": f, "family": fam, "rep": sw["rep"], **d})
    seen = {}
    for fm in forms:
        k = (fm["key"], fm["family"], fm["fixed"],
             json.dumps([{x: y for x, y in fd.items() if x not in ("min", "max", "seen")} for fd in fm["fields"]],
                        sort_keys=True))
        if k not in seen:
            seen[k] = fm
        else:   # same form from another sweep or context: widen the ranges and class combinations
            if "combos" in fm:
                al = {tuple(x) for x in seen[k]["combos"]["allowed"]} | {tuple(x) for x in fm["combos"]["allowed"]}
                seen[k]["combos"]["allowed"] = sorted(al)
            for a, b in zip(seen[k]["fields"], fm["fields"]):
                if "min" in a and "min" in b:
                    a["min"] = min(a["min"], b["min"])
                    a["max"] = max(a["max"], b["max"])
    return list(seen.values())


def main():
    raw = json.loads((HERE / "work" / "learn_raw.json").read_text())
    pc = json.loads((HERE / "work" / "probe_cache.json").read_text())
    forms = build_forms(raw, pc)
    nonlin = sum(1 for fm in forms for fd in fm["fields"] if fd["kind"] == "num" and not fd.get("linear"))
    print(len(forms), "forms;", nonlin, "non-linear num fields")
    (HERE / "work" / "forms_raw.json").write_text(json.dumps(forms))
    # the committed target data: one form per line, stable order
    forms.sort(key=lambda f: (f["key"], f["family"], f["fixed"], json.dumps(f["fields"], sort_keys=True)))
    (HERE / "vspa2_insns.json").write_text("[\n" + ",\n".join(json.dumps(f, sort_keys=True) for f in forms) + "\n]\n")


if __name__ == "__main__":
    main()
