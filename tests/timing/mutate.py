#!/usr/bin/env python3
"""Seeded mutation test for vspa-check.

Applies small, realistic scheduling mistakes to the known-good corpus kernels and
reports, per mutation kind, how often vspa-check reports a NEW finding (one that the
unmutated file does not have). Line numbers never shift: a deleted bundle becomes an
empty line, a moved instruction lands on an existing line.

Usage (from the repository root):
    python3 -I tests/timing/mutate.py [--seed N] [--per-file K] [--bin PATH] [files...]

Only bundles that vspa-check itself sees (its --trace output) are mutated, so code
in inactive #if branches is never touched.
"""
import argparse
import json
import os
import random
import re
import subprocess
import sys
import tempfile
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

LABEL_RE = re.compile(r"^(\s*(?:[A-Za-z0-9_.$]+:\s*)*)(.*)$")


def split_code_comment(line):
    """Return (code, comment) of one source line ('//' comments only)."""
    i = line.find("//")
    if i < 0:
        return line.rstrip("\n"), ""
    return line[:i], line[i:].rstrip("\n")


def parse_bundle(line):
    """(prefix incl. labels, [instructions], comment) or None."""
    code, comment = split_code_comment(line)
    m = LABEL_RE.match(code)
    prefix, body = m.group(1), m.group(2)
    insns = [x.strip() for x in body.split(";")]
    insns = [x for x in insns if x]
    return prefix, insns, comment


def render(prefix, insns, comment):
    body = "; ".join(insns) + (";" if insns else "")
    return (prefix + body + ("    " + comment if comment else "")).rstrip() + "\n"


def mnem(insn):
    return insn.split()[0] if insn.split() else ""


def stem(insn):
    m = mnem(insn)
    base = m.split(".")[0]
    if len(base) >= 3 and base[-1] in "ABCSD":
        base = base[:-1]
    return base.lower(), [s.lower() for s in m.split(".")[1:]]


def is_wr(i):
    s, sfx = stem(i)
    return s == "wr" and not (sfx and sfx[0] in ("fn", "fn1"))


def is_rd(i):
    return stem(i)[0] == "rd"


def is_commit(i):
    s, sfx = stem(i)
    ops = i.split(None, 1)[1].strip() if len(i.split(None, 1)) > 1 else ""
    return s == "ld" and sfx and re.fullmatch(r"[Rr][0-7]", ops) is not None


def is_vload(i):
    s, sfx = stem(i)
    ops = i.split(None, 1)[1].strip() if len(i.split(None, 1)) > 1 else ""
    return s == "ld" and ops.startswith("[") and "ippu" not in sfx and "vcpu" not in sfx


def is_mode(i):
    s, sfx = stem(i)
    return s == "set" and sfx in (["smode"], ["prec"])


def is_nop_only(insns):
    return insns and all(stem(i)[0] in ("nop", "fnop") for i in insns)


# --------------------------------------------------------------------------- mutations
# each returns a list of (description, new_lines) candidates

def move_insn(lines, active, pred, conflict, k_from, delta):
    """Move every instruction matching pred from bundle line k_from to the active
    bundle line delta positions away (in active-line order) if it has no conflict."""
    idx = active.index(k_from)
    j = idx + delta
    if j < 0 or j >= len(active):
        return None
    k_to = active[j]
    pf, ins_f, cf = parse_bundle(lines[k_from])
    pt, ins_t, ct = parse_bundle(lines[k_to])
    moving = [i for i in ins_f if pred(i)]
    if not moving or any(conflict(i) for i in ins_t):
        return None
    if any(stem(i)[0] in ("loop_begin", "loop_end") for i in moving):
        return None
    keep = [i for i in ins_f if not pred(i)]
    new = list(lines)
    new[k_from] = render(pf, keep if keep else ["nop"], cf)
    new[k_to] = render(pt, ins_t + moving, ct)
    return new, k_to


def m_wr_move(lines, active, rng):
    out = []
    for k in active:
        _, ins, _ = parse_bundle(lines[k])
        if any(is_wr(i) for i in ins):
            for d in (-1, +1):
                n = move_insn(lines, active, is_wr, is_wr, k, d)
                if n:
                    out.append((f"wr at line {k+1} moved {d:+d}", n[0], (k, n[1])))
    return out


def m_rd_move(lines, active, rng):
    out = []
    for k in active:
        _, ins, _ = parse_bundle(lines[k])
        if any(is_rd(i) for i in ins):
            for d in (-1, +1):
                n = move_insn(lines, active, is_rd, is_rd, k, d)
                if n:
                    out.append((f"rd group at line {k+1} moved {d:+d}", n[0], (k, n[1])))
    return out


def m_commit_move(lines, active, rng):
    out = []
    for k in active:
        _, ins, _ = parse_bundle(lines[k])
        if any(is_commit(i) for i in ins):
            for d in (-1, +1):
                n = move_insn(lines, active, is_commit, lambda i: is_commit(i) or stem(i)[0] == "fnop", k, d)
                if n:
                    out.append((f"ld.<Rmode> at line {k+1} moved {d:+d}", n[0], (k, n[1])))
    return out


def m_nop_drop(lines, active, rng):
    """Delete a nop-only bundle that sits in a ld -> commit shadow."""
    out = []
    for idx, k in enumerate(active):
        _, ins, _ = parse_bundle(lines[k])
        if not is_nop_only(ins):
            continue
        before = [parse_bundle(lines[x])[1] for x in active[max(0, idx - 2):idx]]
        after = [parse_bundle(lines[x])[1] for x in active[idx + 1:idx + 3]]
        if any(is_vload(i) for b in before for i in b) and any(is_commit(i) for b in after for i in b):
            new = list(lines)
            new[k] = "\n"
            out.append((f"nop at line {k+1} in a ld shadow dropped", new))
    return out


def m_fnop_into(lines, active, rng):
    out = []
    for k in active:
        pf, ins, cf = parse_bundle(lines[k])
        data = [i for i in ins if stem(i)[0] in ("ld", "rd", "wr", "st", "rmad", "cmad", "rmac", "cmac", "dif")]
        if data and not any(stem(i)[0] == "fnop" for i in ins):
            new = list(lines)
            new[k] = render(pf, ins + ["fnop"], cf)
            out.append((f"fnop added to line {k+1}", new))
    return out


def m_mode_adjacent(lines, active, rng):
    """Move a set.Smode/set.prec next to (1 bundle before) the rd that follows it."""
    out = []
    for idx, k in enumerate(active):
        pf, ins, cf = parse_bundle(lines[k])
        if not any(is_mode(i) for i in ins):
            continue
        for j in range(idx + 2, min(idx + 8, len(active))):
            _, insj, _ = parse_bundle(lines[active[j]])
            if any(is_rd(i) for i in insj):
                n = move_insn(lines, active, is_mode, is_mode, k, (j - 1) - idx)
                if n:
                    out.append((f"set.Smode/prec at line {k+1} moved next to the rd at line {active[j]+1}", n[0]))
                break
    return out


def m_setloop_gap(lines, active, rng):
    """Delete the bundles between set.loop and its loop_begin."""
    out = []
    for idx, k in enumerate(active):
        _, ins, _ = parse_bundle(lines[k])
        if not any(stem(i) == ("set", ["loop"]) for i in ins):
            continue
        for j in range(idx + 1, min(idx + 4, len(active))):
            _, insj, _ = parse_bundle(lines[active[j]])
            if any(stem(i)[0] == "loop_begin" for i in insj):
                if j > idx + 1:
                    new = list(lines)
                    for x in active[idx + 1:j]:
                        new[x] = "\n"
                    out.append((f"bundles between set.loop (line {k+1}) and loop_begin removed", new))
                break
    return out


def m_marker_drop(lines, active, rng):
    out = []
    for k in active:
        pf, ins, cf = parse_bundle(lines[k])
        if any(stem(i)[0] == "loop_begin" for i in ins):
            keep = [i for i in ins if stem(i)[0] != "loop_begin"]
            new = list(lines)
            new[k] = render(pf, keep if keep else ["nop"], cf)
            out.append((f"loop_begin at line {k+1} dropped", new))
    return out


KINDS = {
    "wr-move": m_wr_move,
    "rd-move": m_rd_move,
    "commit-move": m_commit_move,
    "nop-drop-ld-shadow": m_nop_drop,
    "fnop-into-bundle": m_fnop_into,
    "mode-next-to-rd": m_mode_adjacent,
    "setloop-gap-removed": m_setloop_gap,
    "loop-begin-dropped": m_marker_drop,
}

# --------------------------------------------------------------------------- driver


def run_check(binary, files, verbose=True):
    args = [binary, "--json"] + (["-v"] if verbose else []) + files
    p = subprocess.run(args, capture_output=True, text=True)
    try:
        return json.loads(p.stdout or "[]")
    except json.JSONDecodeError:
        sys.stderr.write(p.stdout[:500] + p.stderr[:500])
        return []


def traces_of(binary, f):
    """Parse `vspa-check --trace`: list of traces, each a list of
    (0-based line or None for a barrier, [instruction texts])."""
    p = subprocess.run([binary, "--trace", f], capture_output=True, text=True)
    out, cur = [], None
    for ln in p.stdout.splitlines():
        if ln.startswith("== trace"):
            cur = []
            out.append(cur)
            continue
        if cur is None:
            continue
        parts = ln.split("\t")
        if len(parts) >= 3 and parts[1].startswith("L"):
            cur.append((int(parts[1][1:]) - 1, [x.strip() for x in parts[2].split(";") if x.strip()]))
        elif "barrier" in ln:
            cur.append((None, []))
    return out


def active_lines(traces):
    return sorted({l for t in traces for l, _ in t if l is not None})


# ---- equivalence under the measured timing model (mutants that change nothing)

def _newest(flags, k, d, seg):
    q = k - d
    while q >= seg[k]:
        if flags[q]:
            return q
        q -= 1
    return None


def _segs(t):
    seg, s = [], 0
    for k, (l, _) in enumerate(t):
        if l is None:
            s = k + 1
        seg.append(s)
    return seg


def _moved(t, pred, l_from, l_to):
    """Per-position flag of pred after moving pred-instructions from line l_from to l_to."""
    base = [any(pred(i) for i in ins) for _, ins in t]
    out = []
    for (l, ins), b in zip(t, base):
        if l == l_from:
            out.append(False)
        elif l == l_to:
            out.append(True)
        else:
            out.append(b)
    return base, out


def equivalent(traces, kind, l_from, l_to):
    """True if moving the instruction class of `kind` from l_from to l_to does not
    change which op/rd/landing each consumer gets (the mutant is harmless)."""
    for t in traces:
        seg = _segs(t)
        if kind == "wr-move":
            ops = [any(stem(i)[0] in AU for i in ins) for _, ins in t]
            a, b = _moved(t, is_wr, l_from, l_to)
            ca = sorted(_newest(ops, k, 4, seg) or -1 for k in range(len(t)) if a[k])
            cb = sorted(_newest(ops, k, 4, seg) or -1 for k in range(len(t)) if b[k])
        elif kind == "rd-move":
            ops = [any(stem(i)[0] in AU + SAU for i in ins) for _, ins in t]
            a, b = _moved(t, is_rd, l_from, l_to)
            ca = [(_newest(a, k, 2, seg), k) for k in range(len(t)) if ops[k]]
            cb = [(_newest(b, k, 2, seg), k) for k in range(len(t)) if ops[k]]
            # compare by source line of the rd consumed
            ca = [(t[q][0] if q is not None else None, k) for q, k in ca]
            cb = [(t[q][0] if q is not None else None, k) for q, k in cb]
            ca = [(l_to if x == l_from else x, k) for x, k in ca]
        elif kind == "commit-move":
            lds = [any(is_vload(i) or stem(i)[0] in ("ld", "ldh", "ldm") and not is_commit(i) for i in ins)
                   for _, ins in t]
            a, b = _moved(t, is_commit, l_from, l_to)
            ca = sorted(_newest(lds, k, 3, seg) or -1 for k in range(len(t)) if a[k])
            cb = sorted(_newest(lds, k, 3, seg) or -1 for k in range(len(t)) if b[k])
        else:
            return False
        if ca != cb:
            return False
    return True


AU = ("rmad", "cmad", "rmac", "cmac", "maf", "mads", "mafac", "dif", "dit")
SAU = ("rcp", "rrt", "srt", "padd")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--per-file", type=int, default=3, help="mutants per kind and file")
    ap.add_argument("--bin", default=None, help="vspa-check binary (default: a private copy of the"
                    " freshly built one, see encoding/lakebin.py)")
    ap.add_argument("files", nargs="*")
    a = ap.parse_args()
    if a.bin is None:
        sys.path.insert(0, os.path.join(ROOT, "encoding"))
        import lakebin
        a.bin = str(lakebin.exe("vspa-check"))
    files = a.files or sorted(
        os.path.join(dp, f) for dp, _, fs in os.walk(os.path.join(HERE, "corpus")) for f in fs if f.endswith(".sx"))
    rng = random.Random(a.seed)
    stats = defaultdict(lambda: [0, 0, 0, 0])  # total, err, err+warn, any
    misses = defaultdict(list)
    equiv = defaultdict(int)
    with tempfile.TemporaryDirectory() as td:
        for f in files:
            base = run_check(a.bin, [f])
            if any(d["rule"] == "SX-asm-macro" for d in base):
                continue  # not analysed by the checker
            basekeys = {(d["rule"], d["line"]) for d in base}
            lines = open(f, errors="replace").readlines()
            traces = traces_of(a.bin, f)
            active = active_lines(traces)
            if not active:
                continue
            batch = []
            for kind, fn in KINDS.items():
                cands = fn(lines, active, rng)
                rng.shuffle(cands)
                taken = 0
                for cand in cands:
                    if taken >= a.per_file:
                        break
                    desc, new = cand[0], cand[1]
                    if len(cand) > 2 and equivalent(traces, kind, *cand[2]):
                        equiv[kind] += 1
                        continue
                    taken += 1
                    p = os.path.join(td, f"{len(batch):05d}_{os.path.basename(f)}")
                    with open(p, "w") as o:
                        o.writelines(new)
                    batch.append((p, kind, desc))
            if not batch:
                continue
            res = run_check(a.bin, [p for p, _, _ in batch])
            by_file = defaultdict(list)
            for d in res:
                by_file[d["file"]].append(d)
            for p, kind, desc in batch:
                new = [d for d in by_file[p] if (d["rule"], d["line"]) not in basekeys
                       and not d["rule"].startswith("SX-")]
                st = stats[kind]
                st[0] += 1
                e = any(d["severity"] == "error" for d in new)
                w = any(d["severity"] in ("error", "warning") for d in new)
                st[1] += e
                st[2] += w
                st[3] += bool(new)
                if not w:
                    misses[kind].append(f"{os.path.relpath(f, HERE)}: {desc}")
    print("Equivalent mutants skipped (no consumer changes under the timing model): "
          + ", ".join(f"{k} {v}" for k, v in equiv.items()))
    print(f"{'mutation kind':24} {'mutants':>7} {'error':>7} {'err+warn':>9} {'any':>7}")
    tot = [0, 0, 0, 0]
    for kind in KINDS:
        t, e, w, n = stats[kind]
        tot = [x + y for x, y in zip(tot, (t, e, w, n))]
        pct = lambda x: f"{100.0 * x / t:6.1f}%" if t else "     -"
        print(f"{kind:24} {t:7d} {pct(e):>7} {pct(w):>9} {pct(n):>7}")
    t = tot[0]
    print(f"{'TOTAL':24} {t:7d} {100.0*tot[1]/max(t,1):6.1f}% {100.0*tot[2]/max(t,1):8.1f}% {100.0*tot[3]/max(t,1):6.1f}%")
    if os.environ.get("MUTATE_SHOW_MISSES"):
        for kind, ms in misses.items():
            print(f"\n## missed ({kind}): {len(ms)}")
            for m in ms[:40]:
                print("  " + m)


if __name__ == "__main__":
    main()
