"""Check the learned forms against every accepted single-op probe (alone context): the predicted
family-local code must equal the observed one for the form vspa2-as chose."""
from __future__ import annotations

import collections
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import analyze  # noqa: E402
import contexts as C  # noqa: E402
import encode  # noqa: E402
import lex  # noqa: E402


def main():
    raw = json.loads((HERE / "work" / "learn_raw.json").read_text())
    pc = json.loads((HERE / "work" / "probe_cache.json").read_text())
    enc = encode.Encoder.load(sys.argv[1] if len(sys.argv) > 1 else None)
    res = collections.Counter()
    bad = collections.defaultdict(list)
    fa = collections.defaultdict(list)
    for key, ent in raw.items():
        for _h, _v, op in [(None, None, sw["rep"]) for sw in ent["sweeps"]] + \
                [x for sw in ent["sweeps"] for x in sw["variants"]]:
            if any(not -(1 << 31) <= v < (1 << 32) for k, v in lex.lex(op.split(None, 1)[1] if " " in op else "")
                   if k == "num"):
                res["out-of-window"] += 1     # vspa2-as wraps these silently; not part of the spec
                continue
            r = pc.get(C.bundle(op, "alone"))
            if not r:
                continue
            if not r["ok"]:
                # legality: a rejected op must have no candidate (unless another context accepts it)
                if enc.candidates(op):
                    res["false-accept"] += 1
                    fa[key].append(op)
                else:
                    res["reject-ok"] += 1
                continue
            if len(r["w"]) != 1:
                continue
            w = int(r["w"][0], 16)
            f, fam, c = analyze.family(w, "alone")
            cands = enc.candidates(op)
            if fam == "?":      # an all-zero code does not show its family
                fam = next((x[0] for x in cands if x[1] == c), fam)
            hit = [x for x in cands if x[0] == fam and x[1] == c]
            if hit:
                res["exact"] += 1
            elif any(x[0] == fam for x in cands):
                res["wrong"] += 1
                bad[key].append(op)
            else:
                res["nocand"] += 1
                bad[key].append(op)
    print(dict(res))
    for k, v in sorted(fa.items(), key=lambda kv: -len(kv[1]))[:25]:
        print("false-accept", len(v), k, v[:3])
    worst = sorted(bad.items(), key=lambda kv: -len(kv[1]))[:25]
    for k, v in worst:
        print(len(v), k, v[:3])


if __name__ == "__main__":
    main()
