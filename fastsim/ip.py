# SPDX-License-Identifier: Apache-2.0
"""VSPA2: IP registers (`mvip`), for translate.py. What is behind them is the host's (host.h)."""
from scalar import is_reg, rule


@rule("mvip")
def ip_register(cpu, em, st, i, stores):
    """the host's side: S->io(S, write, word index, value, mask, &got) (rt.h). Without one, or if it does not know the register, the run ends"""
    a = i.a
    if len(a) not in (2, 3) or i.cond:
        i.refuse()
    if is_reg(a[0]) and not isinstance(a[1], tuple) and a[0] != "sp":       # a read
        if not isinstance(a[1], int):
            i.refuse()
        mask = cpu.value(em, a[2]) if len(a) == 3 else "0xFFFFFFFFu"
        em.n += 1
        got = f"io_{em.n}"
        em.decls.append(f"uint32_t {got};")
        em.do(f"S->now = S->cycles + cycles + {em.count}u;")
        cpu.stop(em, st, "E_IO", f"!S->io || S->io(S, 0, {a[1]}u, 0, {mask}, &{got})")
        if 0x40 <= a[1] <= 0xFF:                # the slow registers land a bundle later
            cpu.write(em, st, a[0], f"{got} & {mask}", 2)
        else:
            cpu.direct(em, st, a[0], f"{got} & {mask}")
        em.used.add(f"mvip read {a[1]:#x}")
    elif isinstance(a[0], int):
        x = cpu.value(em, a[1])
        mask = cpu.value(em, a[2]) if len(a) == 3 else "0xFFFFFFFFu"
        em.do(f"S->now = S->cycles + cycles + {em.count}u;")
        cpu.stop(em, st, "E_IO", f"!S->io || S->io(S, 1, {a[0]}u, {x}, {mask}, 0)")
        em.used.add(f"mvip write {a[0]:#x}")
    else:
        i.refuse()
