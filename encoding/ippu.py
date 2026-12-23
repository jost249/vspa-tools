"""IPPU (the VSPA's permutation/interleaver unit) instruction encoding, learned like the VCPU's.

IPPU code sits between `.ippu` and `.vcpu` in its own section (.itext); every IPPU bundle is one
32-bit little-endian word. A bundle with several ops (`mv a0, as0; loop_begin 0;`) is the OR of
its ops' codes (observed on the whole corpus, see check()).

    python3 -I encoding/ippu.py learn     # sweep the corpus IPPU ops, write ippu_insns.json
    python3 -I encoding/ippu.py check     # probes and corpus bundles against the learned forms

The sweep and the form derivation are the VCPU ones (learn.NUMS, analyze.derive); only the
register file and the keyword sets differ. Unknown names are symbols for vspa2-as (emitted as 0
plus a relocation), so every register/keyword variant is checked against a symbol sentinel."""
from __future__ import annotations

import collections
import json
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import analyze  # noqa: E402
import lex  # noqa: E402
import nxp  # noqa: E402

# register file (probed: a2, m2, r2 are rejected; as4.. are symbols, not registers)
CLASSES = {
    "a": ["a0", "a1"],
    "as": ["as0", "as1", "as2", "as3"],
    "m": ["m0", "m1"],
    "r": ["r0", "r1"],
    "ptr": ["mem_elem_rd_ptr", "mem_elem_wr_ptr", "r_rd_ptr", "r_wr_ptr"],
}
REGCLASS = {r: c for c, rs in CLASSES.items() for r in rs}
REGS = {r.lower(): r for r in REGCLASS}
analyze.SUBCLASS_EXTRA.update(REGCLASS)
# keyword guesses widen the corpus keywords at each place; rejected ones simply drop out
KEYWORD_GUESS = {"normal", "vindirect", "indirect", "direct", "e8", "e16", "e32", "e64", "e4", "e2", "e1"}
SENTINEL = "zzq_sym"
CACHE = HERE / "work" / "ippu_cache.json"
OUT = HERE / "ippu_insns.json"
_lock = threading.Lock()
_cache: dict | None = None


def ilex(args: str, syms=None, keywords=None):
    return lex.lex(args, syms, regs=REGS, keywords=keywords if keywords is not None else KEYWORDS)


def corpus_ops() -> list[list[str]]:
    """Every IPPU bundle of the corpus, as a list of op texts."""
    import asm
    out = []
    for sl in sorted((HERE / "work" / "corpus").glob("*.sl")):
        _secs, a = asm.assemble_text(sl.read_text())
        out += [b for b in a.ippu_bundles]
    return out


KEYWORDS: set[str] = set(KEYWORD_GUESS)


def sig_of(lx) -> str:
    return ".".join(REGCLASS[v] if k == "reg" else ("p" if k == "p" else "num" if k == "sym" else k)
                    for k, v in lx)


def key_of(op: str, syms=None):
    mn, args = lex.split_op(op)
    lx = ilex(args, syms)
    return (mn.lower(), lex.skeleton(lx), sig_of(lx)), lx


# ------------------------------------------------------------------------------------------------
# probing


def _load():
    global _cache
    if _cache is None:
        _cache = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    return _cache


def _one(bundle: str):
    """A bundle, or a whole program (key 'PROG\n' + lines: then every word is returned)."""
    prog = bundle.startswith("PROG\n")
    body = bundle[5:].replace("\n", "\n    ") if prog else bundle
    secs = nxp.sections_of_text(f"    .ippu\n    .section .itext\n_p:\n    {body}\n")
    t = secs.get(".itext")
    if prog:
        if not t:
            return {"ok": False}
        return {"ok": True, "w": [f"{int.from_bytes(t[i:i + 4], 'little'):08x}" for i in range(0, len(t), 4)]}
    if not t or len(t) != 4:
        return {"ok": False}
    return {"ok": True, "w": f"{int.from_bytes(t, 'little'):08x}"}


def marker_prog(op: str) -> str:
    """loop_end N is only accepted after a loop_begin N; its bits land on the previous bundle."""
    return "PROG\n" + op.replace("loop_end", "loop_begin", 1) + ";\nnop;\n" + op + ";"


def marker_code(op: str) -> int | None:
    r = probe([marker_prog(op)])[marker_prog(op)]
    if not r["ok"] or len(r["w"]) != 3 or int(r["w"][2], 16) != 0:
        return None
    return int(r["w"][1], 16)


def probe(bundles: list[str], jobs: int = 16) -> dict[str, dict]:
    c = _load()
    todo = sorted({b for b in bundles if b not in c})
    if todo:
        with ThreadPoolExecutor(jobs) as ex:
            for b, r in zip(todo, ex.map(_one, todo)):
                c[b] = r
        CACHE.parent.mkdir(parents=True, exist_ok=True)
        tmp = CACHE.with_suffix(".tmp")
        tmp.write_text(json.dumps(c))
        tmp.replace(CACHE)
    return {b: c[b] for b in bundles}


def code(bundle: str) -> int | None:
    r = probe([bundle])[bundle]
    return int(r["w"], 16) if r["ok"] else None


# ------------------------------------------------------------------------------------------------
# sweeps


def variants(mn: str, lx, kwplace):
    import learn
    holes, out = [], []
    idn = 0
    for i, (k, v) in enumerate(lx):
        if k == "reg":
            vals = CLASSES[REGCLASS[v]]
            holes.append({"i": i, "kind": "reg", "base": v})
            vk = "reg"
        elif k in ("num", "sym"):
            b = v if k == "num" else 0
            vals = sorted(set(learn.NUMS) | {b ^ (1 << j) for j in range(33)})
            holes.append({"i": i, "kind": "num", "base": b})
            vk = "num"
        elif k == "id":
            vals = sorted(kwplace[(mn.lower(), idn)] | KEYWORD_GUESS)
            holes.append({"i": i, "kind": "id", "base": v.lower()})
            idn += 1
            vk = "id"
        else:
            continue
        for val in vals:
            y = list(lx)
            y[i] = (vk, val)
            out.append((len(holes) - 1, val, f"{mn} {lex.render(y)}".strip()))
        if vk in ("reg", "id"):        # symbol sentinel: a name vspa2-as would take as a label
            y = list(lx)
            y[i] = ("id", SENTINEL)
            out.append((len(holes) - 1, SENTINEL, f"{mn} {lex.render(y)}".strip()))
    return holes, out


def in_bundle(op: str, partners: list[str]) -> str:
    return "; ".join([op] + partners) + ";"


def learn_all():
    bundles = corpus_ops()
    kwplace = collections.defaultdict(set)
    for b in bundles:
        for op in b:
            mn, args = lex.split_op(op)
            for j, (_k, name) in enumerate(x for x in ilex(args) if x[0] == "id"):
                kwplace[(mn.lower(), j)].add(name.lower())
    global KEYWORDS
    KEYWORDS = set(KEYWORD_GUESS) | {n for s in kwplace.values() for n in s}
    # every distinct op with the partner ops it needs (ops rejected alone, e.g. loop_end, are swept
    # inside their corpus bundle; their own code is the bundle's minus the partners')
    ops = {}
    for b in bundles:
        for op in b:
            ops.setdefault(op, [o for o in b if o != op])
    sweeps = []
    for op, partners in sorted(ops.items()):
        mn, args = lex.split_op(op)
        lx = [("num", 0) if k == "sym" else (k, v.lower() if k == "id" else v) for k, v in ilex(args)]
        rep = f"{mn} {lex.render(lx)}".strip()
        ctx = []
        if mn.lower() == "loop_end":
            ctx = ["MARKER"]
        elif code(in_bundle(rep, [])[:-1] + ";") is None:
            ctx = [p for p in partners]
            if code(in_bundle(rep, ctx)) is None:
                print("ippu: no context accepts", rep, ctx)
                continue
        holes, vs = variants(mn, lx, kwplace)
        sweeps.append({"rep": rep, "ctx": ctx, "holes": holes, "variants": vs})
    probe([marker_prog(op) if sw["ctx"] == ["MARKER"] else in_bundle(op, sw["ctx"])
           for sw in sweeps for op in [sw["rep"]] + [v[2] for v in sw["variants"]]]
          + [in_bundle(p, []) for sw in sweeps for p in sw["ctx"] if p != "MARKER"])
    forms = []
    for sw in sweeps:
        marker = sw["ctx"] == ["MARKER"]

        def opcode(op):
            return marker_code(op) if marker else code(in_bundle(op, sw["ctx"]))
        pc = 0
        for p in ([] if marker else sw["ctx"]):
            c = code(in_bundle(p, []))
            pc |= c or 0
        base = opcode(sw["rep"])
        sent = {}
        for h, v, op in sw["variants"]:
            if v == SENTINEL:
                sent[h] = opcode(op)
        group = [(None, None, base ^ pc)]
        for h, v, op in sw["variants"]:
            if v == SENTINEL:
                continue
            c = opcode(op)
            if c is None or (sent.get(h) is not None and c == sent[h]):
                continue
            group.append((h, v, c ^ pc))
        mn, args = lex.split_op(sw["rep"])
        lx = ilex(args)
        k = (mn.lower(), lex.skeleton(lx), sig_of(lx))
        for d in analyze.derive(group, sw["holes"]) or []:
            forms.append({"key": "|".join(k), "mnemonic": k[0], "skeleton": k[1], "sig": k[2], "ctx": "ippu",
                          "format": "IPPU", "family": "I", "rep": sw["rep"], **d,
                          **({"marks_previous": True} if marker else {})})
    seen = {}
    for fm in forms:
        kk = (fm["key"], fm["fixed"], json.dumps([{x: y for x, y in fd.items() if x not in ("min", "max")}
                                                   for fd in fm["fields"]], sort_keys=True))
        if kk not in seen:
            seen[kk] = fm
        else:
            for a, b in zip(seen[kk]["fields"], fm["fields"]):
                if "min" in a and "min" in b:
                    a["min"], a["max"] = min(a["min"], b["min"]), max(a["max"], b["max"])
            if "combos" in fm:
                al = {tuple(x) for x in seen[kk]["combos"]["allowed"]} | {tuple(x) for x in fm["combos"]["allowed"]}
                seen[kk]["combos"]["allowed"] = sorted(al)
    forms = sorted(seen.values(), key=lambda f: (f["key"], f["fixed"]))
    OUT.write_text("[\n" + ",\n".join(json.dumps(f, sort_keys=True) for f in forms) + "\n]\n")
    (HERE / "work" / "ippu_sweeps.json").write_text(json.dumps(sweeps))
    print(len(sweeps), "ops swept,", len(forms), "IPPU forms")


# ------------------------------------------------------------------------------------------------
# encoder


class Encoder:
    def __init__(self, forms):
        self.by = collections.defaultdict(list)
        kws = set(KEYWORD_GUESS)
        for f in forms:
            for fd in f["fields"]:
                if fd["kind"] == "id":
                    kws |= set(fd["table"])
        self.keywords = kws
        for f in forms:
            mn, args = lex.split_op(f["rep"])
            lx = ilex(args, keywords=kws)
            self.by[(mn.lower(), lex.skeleton(lx), sig_of(lx))].append(f)

    @classmethod
    def load(cls, path=None):
        return cls(json.loads(Path(path or OUT).read_text()))

    def candidates(self, op: str, syms=None):
        import encode
        mn, args = lex.split_op(op)
        lx = ilex(args, syms, keywords=self.keywords)
        k = (mn.lower(), lex.skeleton(lx), sig_of(lx))
        return encode.match_forms(self.by.get(k, []), lx, lambda r: REGCLASS.get(r, r))

    def bundle(self, ops: list[str], syms=None) -> tuple[int, int]:
        """(word, bits for the previous word): loop_end markers land on the bundle before."""
        w = prev = 0
        for op in ops:
            cs = self.candidates(op, syms)
            if not cs:
                raise ValueError(f"no IPPU encoding for {op!r}")
            if cs[0][2].get("marks_previous"):
                prev |= cs[0][1]
            else:
                w |= cs[0][1]
        return w, prev


def check():
    enc = Encoder.load()
    sweeps = json.loads((HERE / "work" / "ippu_sweeps.json").read_text())
    res = collections.Counter()
    bad = []
    for sw in sweeps:
        if sw["ctx"]:
            continue
        for op in [sw["rep"]] + [v[2] for v in sw["variants"] if v[1] != SENTINEL]:
            if any(not -(1 << 31) <= v < (1 << 32) for k, v in ilex(lex.split_op(op)[1]) if k == "num"):
                res["out-of-window"] += 1
                continue
            c = code(in_bundle(op, []))
            cs = [x[1] for x in enc.candidates(op)]
            if c is None:
                res["reject-ok" if not cs else "false-accept"] += 1
                if cs:
                    bad.append(("false-accept", op))
            elif c in cs:
                res["exact"] += 1
            else:
                res["wrong" if cs else "nocand"] += 1
                bad.append(("wrong" if cs else "nocand", op, hex(c), [hex(x) for x in cs]))
    print("probes", dict(res))
    for b in bad[:20]:
        print("  ", b)
    res = collections.Counter()
    for b in corpus_ops():
        if any(lex.split_op(o)[0].lower() == "loop_end" for o in b):
            continue                 # needs its loop: checked with the whole corpus (check_corpus.py)
        c = code(in_bundle(b[0], b[1:]))
        try:
            ours, _prev = enc.bundle(b)
        except ValueError as e:
            res["no-encoding"] += 1
            print("  ", e)
            continue
        res["identical" if ours == c else "differ"] += 1
        if ours != c:
            print("   differ", b, hex(c or 0), hex(ours))
    print("corpus bundles", dict(res))


if __name__ == "__main__":
    {"learn": learn_all, "check": check}[sys.argv[1]]()
