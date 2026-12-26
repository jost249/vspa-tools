# SPDX-License-Identifier: Apache-2.0
"""VSPA2: `set.loop`, for translate.py, which has the loops themselves."""
from scalar import rule


@rule("set.loop")
def hardware_loop(cpu, em, st, i, stores):
    a = i.a
    if len(a) == 1:
        i.refuse("without a size it keeps an older one")
    if len(a) != 2 or not isinstance(a[1], int) or not 1 <= a[1] <= 1024:
        i.refuse()
    cpu.lvalue(em, "loopn")
    em.dirty.add("loopn")
    em.do(f"loopn = {cpu.value(em, a[0])};")
    em.do(f"if (loopn > 65536u) {{ S->pc = {em.at}u; return E_LOOP; }}")    # the ISS stops there; 0 runs the body 65,536 times
    st.static["loopsize"] = a[1]
    st.static["loopk"] = a[0] if isinstance(a[0], int) else None
