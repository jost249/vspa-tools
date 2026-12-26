# SPDX-License-Identifier: Apache-2.0
"""Runs sum.elf: python3 -I sum.py sum.elf"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import fastsim         # noqa: E402

m = fastsim.Model()
entry, symbols = m.load_elf(sys.argv[1])
m.boot(entry)
m.run(100)                                      # at least 100 steps of two cycles
answer = int(m.read_words(symbols["_answer"], 1)[0])
print("answer", answer)
raise SystemExit(answer != 55)
