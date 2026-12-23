"""Run vspa-check on the rule tests here and compare its reports with the `; // expect RULE`
markers: every marked line must be reported with its rule, and the rules named in a file must
report nothing else in that file. `expect RULE:error` (or `:warning`) also checks the severity. A
line `// vspa-check-args: ARGS` passes ARGS to vspa-check (e.g. `--strict`).

    python3 -I tests/timing/rules/check_rules.py
"""
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent.parent / "encoding"))
from lakebin import exe  # noqa: E402

bad = 0
for f in sorted(HERE.glob("*.sx")):
    text = f.read_text()
    marks = [(i + 1, m.group(1)) for i, ln in enumerate(text.splitlines())
             if (m := re.search(r";\s*//\s*expect\s+(\S+)", ln))]
    sev = {(ln, r.split(":")[0]): r.split(":")[1] for ln, r in marks if ":" in r}
    want = {(ln, r.split(":")[0]) for ln, r in marks}
    rules = {r for _, r in want}
    args = (m.group(1).split() if (m := re.search(r"//\s*vspa-check-args:\s*(.*)", text)) else [])
    out = subprocess.run([str(exe("vspa-check")), *args, str(f)], capture_output=True, text=True).stdout
    found = {(int(m.group(1)), m.group(3)): m.group(2)
             for m in re.finditer(r":(\d+): (\w+)\[([^\]]+)\]", out)}
    got = {g for g in found if g[1] in rules}
    for (line, r), s in sorted(sev.items()):
        if (line, r) in found and found[(line, r)] != s:
            bad += 1
            print(f"{f.name}:{line}: {r} reported as {found[(line, r)]}, expected {s}")
    for line, r in sorted(want - got):
        bad += 1
        print(f"{f.name}:{line}: {r} expected, not reported")
    for line, r in sorted(got - want):
        bad += 1
        print(f"{f.name}:{line}: {r} reported, not expected")
    print(f"{f.name}: {len(want)} expected, {len(want & got)} reported")
print("PASS" if bad == 0 else f"FAIL ({bad})")
sys.exit(1 if bad else 0)
