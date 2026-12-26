# SPDX-License-Identifier: Apache-2.0
"""VSPA2: the scalar instructions (moves, arithmetic, compare, loads and stores, jumps, IP registers), for translate.py.

A result lands some bundles later and nothing waits for it. A write is therefore a queue entry in the translation state: `write` puts it
in, `commit` (end of each bundle) lands what is due. All reads of a bundle come before its writes."""
import re

from translate import Unsupported

CONDS = ("eq", "ne", "cs", "cc", "hi", "ls", "ge", "lt", "gt", "le", "mi", "pl", "vs", "vc")
# latencies: the first bundle that sees the value is this many bundles behind the writer
ALU, LOAD, MPY, FLAGS, DIV = 1, 4, 4, 2, 7
# fl, the flags: bit 0 zero, 1 borrow, 2 negative, 3 overflow
FL = {"eq": "fl & 1u", "ne": "!(fl & 1u)", "cs": "fl & 2u", "cc": "!(fl & 2u)", "hi": "!(fl & 3u)", "ls": "fl & 3u",
      "mi": "fl & 4u", "pl": "!(fl & 4u)", "vs": "fl & 8u", "vc": "!(fl & 8u)",
      "lt": "((fl >> 2) ^ (fl >> 3)) & 1u", "ge": "!(((fl >> 2) ^ (fl >> 3)) & 1u)",
      "gt": "!((fl & 1u) | (((fl >> 2) ^ (fl >> 3)) & 1u))", "le": "(fl & 1u) | (((fl >> 2) ^ (fl >> 3)) & 1u)"}
ADDRESS = 0xFFFFF                               # a stepped address register, and an address, have 20 bits on the ISS


def is_reg(x):
    return isinstance(x, str) and bool(re.fullmatch(r"a1?\d|g\d|g1[01]|sp", x))


def is_mem(x):
    return isinstance(x, tuple) and x and x[0] == "mem"


def shape(a):
    """the operands in a word each: register, constant, memory"""
    def one(x):
        if isinstance(x, int):
            return "imm"
        if is_mem(x):
            _, base, sign, i, post = x
            b = one(base)
            i = "" if i == 0 else ("+imm" if isinstance(i, int) else "+-"[sign < 0] + one(i))
            return f"[{b}]{i}" if post else f"[{b}{i}]"
        return ("sp" if x == "sp" else x[0]) if is_reg(x) else str(x)
    return " ".join(one(x) for x in a)


class Ins:
    def __init__(self, m, a):
        self.m, self.a = m, a
        head, *suffix = m.split(".")
        self.cond = suffix[-1] if suffix and suffix[-1] in CONDS else None
        self.base = ".".join([head] + suffix[:-1]) if self.cond else m          # without the condition

    def refuse(self, why=""):
        raise Unsupported(f"instruction {self.m} {shape(self.a)}" + (f": {why}" if why else ""))


RULES = {}


def rule(*names):
    """for the instructions of these names, without their condition"""
    def put(handler):
        for n in names:
            assert n not in RULES, n
            RULES[n] = handler
        return handler
    return put


class Scalar:
    # ── the queue of writes ──
    def lvalue(self, em, r):
        if r not in ("fl", "loopn") and not is_reg(r):
            raise Unsupported(f"register {r}")
        em.regs.add(r)
        return r

    def write(self, em, st, reg, expr, latency, cond=None):
        """`cond`: a C expression, evaluated now; if it is false, nothing is written when the value lands"""
        queue = st.static["wq"]
        if any(r == reg and d == latency for r, d in queue):
            raise Unsupported(f"two writes of {reg} that land together")
        value = em.new("uint32_t", expr, "w")
        st.static["wq"] = tuple(sorted(queue + ((reg, latency),)))
        st.values[f"w_{reg}_{latency}"] = value
        if cond:
            st.values[f"wc_{reg}_{latency}"] = em.new("uint32_t", cond, "c")

    def commit(self, em, st):
        queue, fresh = [], []
        for reg, d in sorted(st.static["wq"], key=lambda e: (e[1], e[0])):
            value = st.values.pop(f"w_{reg}_{d}")
            cond = st.values.pop(f"wc_{reg}_{d}", None)
            if d == 1:
                em.do((f"if ({cond[1]}) " if cond else "") + f"{self.lvalue(em, reg)} = {value[1]};")
                em.dirty.add(reg)
                fresh.append(reg)
                if reg in self.jumped:          # keep the address of code that a `mv` put into a register for a jump
                    x = None if cond else em.const.get(value[1])
                    code = {**dict(st.static["code"]), reg: 4 * x if x in self.starts else None}
                    st.static["code"] = tuple(sorted((r, x) for r, x in code.items() if x is not None))
            else:
                queue.append((reg, d - 1))
                st.values[f"w_{reg}_{d - 1}"] = value
                if cond:
                    st.values[f"wc_{reg}_{d - 1}"] = cond
        st.static["wq"] = tuple(sorted(queue))
        st.static["fresh"] = tuple(sorted(r for r in fresh if r[0] == "g"))

    def direct(self, em, st, reg, expr, cond=None):
        """a write for the next bundle. It beats a result that lands with it, whatever the order; a write whose
        condition is false does not, the result lands"""
        value = c = None
        if (reg, 1) in st.static["wq"]:
            if st.static["direct"] and reg in st.static["direct"]:
                raise Unsupported(f"two writes of {reg} in one bundle")
            st.static["wq"] = tuple(e for e in st.static["wq"] if e != (reg, 1))
            old, oc = st.values.pop(f"w_{reg}_1"), st.values.pop(f"wc_{reg}_1", None)
            if cond:                            # one write for both: the own one if its condition holds, else what was on the way
                c = em.new("uint32_t", cond, "c")
                value = em.new("uint32_t", f"{c[1]} ? ({expr}) : {old[1]}", "w")
                c = oc and em.new("uint32_t", f"{c[1]} || {oc[1]}", "c")
                cond = None
        st.static["direct"] += (reg,)
        queue = st.static["wq"]                 # writes on their way that land later stay: they do not meet this one
        st.values[f"w_{reg}_1"] = value or em.new("uint32_t", expr, "w")
        if cond:
            c = em.new("uint32_t", cond, "c")
        if c:
            st.values[f"wc_{reg}_1"] = c
        st.static["wq"] = tuple(sorted(queue + ((reg, 1),)))

    def flush(self, em, st):
        while st.static["wq"]:
            self.commit(em, st)

    def read(self, em, r):
        return em.new("uint32_t", self.lvalue(em, r), "g")

    def value(self, em, x):
        if isinstance(x, int):
            return f"{x & 0xFFFFFFFF}u"
        if is_reg(x):
            return self.read(em, x)[1]
        raise Unsupported(f"operand {x}")

    # ── jumps ──
    def condition(self, em, cond):
        if cond not in CONDS:
            raise Unsupported(f"condition {cond}")
        self.lvalue(em, "fl")
        return FL[cond]

    def jump(self, em, st, m, a):
        kind, _, cond = m.partition(".")
        em.used.add(f"{m} {shape(a)}".strip())
        if cond:
            st.values["brc"] = em.new("uint32_t", self.condition(em, cond), "c")
        if kind == "rts":
            return ("rts", None)
        x = a[0]
        if isinstance(x, int):
            return (kind, 4 * x)
        # a register jump sees its register as the bundle before would (ISS): translate.py keeps that value in jprev_ when one lands
        if "jprev_" + x not in st.values and x in st.static["fresh"]:
            raise Unsupported(f"{m} {x} right behind a write of {x}")
        to = dict(st.static["code"]).get(x)
        if "jprev_" + x in st.values:
            st.values["brt"], to = st.values["jprev_" + x], None
        else:
            st.values["brt"] = self.read(em, x)
        return (kind, "reg" if to is None else f"reg:{to}")

    def code_addresses(self, program, kind):
        """where a jump to a register can go: labels whose address the program puts into a register. A jump to another place ends the run"""
        if program not in self.targets:
            labels = {a for a in program.labels.values()}
            self.targets[program] = sorted({4 * a[1] for b in program.bundles if isinstance(b, list) for m, a in b
                                            if m == "mv" and len(a) == 2 and isinstance(a[1], int) and a[1] and 4 * a[1] in labels})
        return self.targets[program]

    # ── memory: `ad` is the byte address, twice the half-word address of the core ──
    def address(self, em, st, x, size, scale=1, update=False):
        """-> C variable with the byte address, checked; a step of the base is queued. `update` (the .u forms): the base is stepped first and
        the sum is the address; the base is written, and so cut, also without an offset"""
        _, base, sign, i, post = x
        b = self.lvalue(em, base)
        if isinstance(i, int):
            off = f"{sign * i * scale & 0xFFFFFFFF}u"
        else:
            off = f"{'-' if sign < 0 else ''}{scale}u * {self.lvalue(em, i)}"
        h = b if post or i == 0 else f"{b} + {off}"
        low = {128: 63, 4: 1, 2: 0}[size]       # a word at an odd half-word is the one at the even one below it, a line likewise
        ad = em.new("uint32_t", f"(({h}) & {ADDRESS & ~low}u) * 2u", "ad")[1]
        self.checked(em, ad, size)
        if post or update:                      # every register that a step writes keeps 20 bits (ISS), a g register too
            self.direct(em, st, base, f"({b} + {off}) & {ADDRESS}u")
        return ad

    def checked(self, em, ad, size):
        em.do(f"if (__builtin_expect({ad} > mem_end - {size}u, 0)) {{ S->pc = {em.at}u; S->bad = {ad}; return E_MEM; }}")

    def stop(self, em, st, code, unless=None):
        """end the run here with the registers in the State, always or if the C condition `unless` holds"""
        em.do(f"if ({unless or '1'}) {{")
        self.registers(em, st)
        em.do(f"S->cycles += cycles + {em.count}u;")
        em.do(f"S->pc = {em.at}u;")
        em.do(f"return {code};")
        em.do("}")

    def result(self, em, st, i, dst, expr, latency=ALU):
        """a write, under the condition of the instruction if it has one"""
        cond = self.condition(em, i.cond) if i.cond else None
        if latency == ALU:
            self.direct(em, st, dst, expr, cond)
        else:
            self.write(em, st, dst, expr, latency, cond)              # the condition is read now, not when the result lands

    # ── one instruction ──
    def scalar(self, em, st, m, a, stores):
        """`stores`: the C lines of the memory writes of this bundle, to run behind all its reads"""
        i = Ins(m, a)
        handler = RULES.get(i.base)
        if not handler:
            i.refuse()
        em.used.add(f"{m} {shape(a)}".strip())
        handler(self, em, st, i, stores)

    def compiled_modes(self, st, what):
        """control registers 4 and 22 change ordinary instructions"""
        for n in (4, 22):
            if self.creg(st, n) != 0:
                raise Unsupported(f"{what} while control register {n} is not 0")

    def creg(self, st, n):
        return dict(st.static["creg"]).get(n, 0)


# ── the rules ──
@rule("nop")
def nothing(cpu, em, st, i, stores):
    pass


# The operand shapes with sp that were compared (bench/random_scalar.py). A write of sp keeps 20 bits
SP_SHAPES = {"mv": ("g sp", "a sp", "sp sp", "sp g", "sp a", "sp imm"),
             "add": ("g sp imm", "a sp imm", "g sp g", "sp g g", "sp g imm", "sp sp imm", "sp imm"),
             "sub": ("g sp imm", "a sp imm", "g sp g", "sp g g", "sp g imm", "sp sp imm", "sp imm"),
             "and": ("g sp imm", "sp imm", "sp sp imm", "sp g imm"), "rsub": ("sp imm",), "cmp": ("sp imm", "sp g", "g sp")}


def operands(i, *counts):
    """registers and constants, and with sp only what was compared"""
    if len(i.a) not in counts or not all(is_reg(x) or isinstance(x, int) for x in i.a):
        i.refuse()
    if "sp" in i.a and shape(i.a) not in SP_SHAPES.get(i.base, ()):
        i.refuse("not compared")


def cut(d, e):
    """what `d` keeps of a result: add and sub into an address register or sp, and every write of sp, keep 20 bits (ISS)"""
    return f"({e}) & {ADDRESS}u" if d == "sp" else e


@rule("mv")
def move(cpu, em, st, i, stores):
    operands(i, 2)
    d, x = i.a
    if not is_reg(d):
        i.refuse()
    cpu.result(em, st, i, d, cut(d, cpu.value(em, x)))


ARITHMETIC = ("add", "sub", "and", "and.z", "or", "xor", "mpy", "mpy.s", "mpy.z", "div", "mod", "div.s", "mod.s", "div.z", "mod.z", "sl", "sr", "sr.s",
              "rsub", "add.ucc", "add.ucc.s", "add.ucc.z", "sub.ucc", "sub.ucc.s", "sub.ucc.z")


@rule(*ARITHMETIC)
def arithmetic(cpu, em, st, i, stores):
    a, op = i.a, i.base
    operands(i, 2, 3)
    d = a[0]
    if not is_reg(d) or op == "rsub" and (len(a) != 2 or not isinstance(a[1], int)):
        i.refuse()
    if i.cond and op in ("rsub", "and.z"):
        i.refuse("not compared with a condition")
    ucc = ".ucc" in op
    if ucc:
        op = op[:3]                             # .s and .z say how the constant was widened; the operand is the wide one
    x = cpu.value(em, a[1] if len(a) == 3 else d)
    k = a[-1]
    if op == "and" and len(a) == 2 and isinstance(k, int) and 0 <= k < 65536:
        k |= 0xFFFF0000                         # this form is 16 bits wide and keeps the upper half
    if op == "and.z" and not (len(a) == 2 and isinstance(k, int)):
        i.refuse()
    if op == "add" and d[0] == "a" and len(a) == 2 and isinstance(k, int) and -256 <= k < -128 and st.static["direct"]:
        i.refuse("beside another write, which the ISS then drops")     # seen with mv; these constants only
    y = cpu.value(em, k)
    if op in ("add", "sub", "rsub"):
        cpu.compiled_modes(st, op)
    if op in ("div", "mod") and len(a) == 2 and isinstance(k, int):
        op += ".s"                              # with a constant and no suffix this is the signed form (ISS); with registers it is unsigned
    name = op.removesuffix(".z")
    if name == "mpy.s":
        name = "mpy"                            # the low 32 bits do not depend on the sign
    expr = {"add": f"{x} + {y}", "sub": f"{x} - {y}", "and": f"{x} & {y}", "or": f"{x} | {y}", "xor": f"{x} ^ {y}", "mpy": f"{x} * {y}",
            "rsub": f"{y} - {x}",
            "div": f"{y} ? {x} / {y} : 0xFFFFFFFFu", "mod": f"{y} ? {x} % {y} : {x}", "div.s": f"s_div({x}, {y})", "mod.s": f"s_mod({x}, {y})",
            "sl": f"{x} << ({y} & 31u)", "sr": f"{x} >> ({y} & 31u)", "sr.s": f"(uint32_t)((int32_t){x} >> ({y} & 31u))"}
    e = expr[name]
    if op in ("add", "sub") and d[0] == "a":
        e = f"({e}) & {ADDRESS}u"
    e = cut(d, e)
    if ucc:
        if d[0] != "g":
            i.refuse()
        if op == "sub":
            flags = f"compare({x}, {y})"
        else:                                   # zero, carry, negative, signed overflow of the sum
            flags = (f"((uint32_t)({x} + {y}) == 0) | (uint32_t)((uint32_t)({x} + {y}) < {x}) << 1 | (({x} + {y}) >> 31) << 2"
                     f" | ((~({x} ^ {y}) & ({x} ^ ({x} + {y}))) >> 31) << 3")
        cpu.write(em, st, "fl", flags, FLAGS, cpu.condition(em, i.cond) if i.cond else None)
    late = {"mpy": MPY, "div": DIV, "mod": DIV}.get(name.split(".")[0], ALU)
    cpu.result(em, st, i, d, e, late)


# one value from another
UNARY = {"not": "~{x}",
         "abs": "{x} == 0x80000000u ? 0x7FFFFFFFu : {x} >> 31 ? 0u - {x} : {x}",         # the smallest number stays in range
         "ff1": "{x} ? 31u - (uint32_t)__builtin_clz({x}) : 0xFFFFFFFFu",                # the number of the highest one
         "mvh.s": "(uint32_t)(int32_t)(int16_t){x}"}                                     # the lower half, sign-extended


@rule(*UNARY)
def unary(cpu, em, st, i, stores):
    operands(i, 2)
    if not all(is_reg(x) and x[0] == "g" for x in i.a) or i.cond and i.base in ("abs", "ff1"):
        i.refuse()
    cpu.result(em, st, i, i.a[0], UNARY[i.base].format(x=cpu.value(em, i.a[1])))


@rule("bclr", "bset")
def bit_change(cpu, em, st, i, stores):
    """the last operand: the number of a bit, or (bclr) a register with the bits to clear"""
    operands(i, 3)
    d, x, k = i.a
    if i.cond or d[0] != "g" or not is_reg(x) or x[0] != "g":
        i.refuse()
    if isinstance(k, int):
        if not 0 <= k < 32:
            i.refuse()
        m = f"{1 << k}u"
    elif i.base == "bclr" and k[0] == "g":
        m = cpu.value(em, k)
    else:
        i.refuse()
    x = cpu.value(em, x)
    cpu.result(em, st, i, d, f"{x} & ~{m}" if i.base == "bclr" else f"{x} | {m}")


@rule("cmp")
def compare(cpu, em, st, i, stores):
    """also cmp.eq and cmp.ne: with a condition that does not hold, the flags stay"""
    operands(i, 2)
    if i.cond not in (None, "eq", "ne"):
        i.refuse()
    x, y = cpu.value(em, i.a[0]), cpu.value(em, i.a[1])
    # an address register makes the comparison unsigned: negative is the borrow, overflow never. sp is compared like a g register
    f = "compare_address" if any(is_reg(o) and o[0] == "a" for o in i.a) else "compare"
    cpu.write(em, st, "fl", f"{f}({x}, {y})", FLAGS, cpu.condition(em, i.cond) if i.cond else None)


@rule("btst")
def bit_test(cpu, em, st, i, stores):
    a = i.a
    if not (len(a) == 2 and is_reg(a[0]) and a[0] != "sp" and isinstance(a[1], int) and 0 <= a[1] < 32) or i.cond:
        i.refuse()
    # zero and negative of the one bit; borrow and overflow of the last cmp, also of one in the bundle before
    old = cpu.lvalue(em, "fl")
    if ("fl", 1) in st.static["wq"]:
        c = st.values.get("wc_fl_1")
        old = f"({c[1]} ? {st.values['w_fl_1'][1]} : {old})" if c else st.values["w_fl_1"][1]
    cpu.write(em, st, "fl", f"bit_test({old}, {cpu.value(em, a[0])}, {a[1]})", FLAGS)


# ── loads and stores: bytes, and what an index counts in half-words ──
SIZES = {"ld": 4, "ld.x2": 4, "ld.u": 4, "ld.u.x2": 4, "ldh": 2, "ldh.s": 2, "st": 4, "st.x2": 4, "st.u.x2": 4, "sth": 2}


@rule("ld", "ld.x2", "ld.u", "ld.u.x2", "ldh", "ldh.s")
def load(cpu, em, st, i, stores):
    if len(i.a) != 2 or not is_reg(i.a[0]) or i.a[0] == "sp" or i.cond:
        i.refuse()
    d, m = i.a
    cpu.compiled_modes(st, "a load")
    size = SIZES[i.base]
    if isinstance(m, int) and i.base in ("ld", "ldh"):
        ad = em.new("uint32_t", f"{(m & ADDRESS & ~(size // 2 - 1)) * 2}u", "ad")[1]
        cpu.checked(em, ad, size)
    elif is_mem(m):
        ad = cpu.address(em, st, m, size, 2 if i.base.endswith(".x2") else 1, ".u" in i.base)
    else:
        i.refuse()
    get = {"ldh": "rd16", "ldh.s": "rd16s"}.get(i.base, "rd32")
    cpu.write(em, st, d, f"{get}(mem + {ad})", LOAD)                  # an a register takes all 32 bits
    cpu.data_register(st)


@rule("st", "st.x2", "st.u.x2", "sth")
def store(cpu, em, st, i, stores):
    if len(i.a) != 2 or i.cond:
        i.refuse()
    m, x = i.a
    cpu.compiled_modes(st, "a store")
    size = SIZES[i.base]
    if x == "sp":
        i.refuse()
    if isinstance(m, int) and i.base in ("st", "sth"):
        if m & size // 2 - 1:
            i.refuse("an odd address")
        ad = em.new("uint32_t", f"{(m & ADDRESS) * 2}u", "ad")[1]
        cpu.checked(em, ad, size)
        value = cpu.value(em, x)
    elif is_mem(m):
        value = cpu.value(em, x)                                        # read before the base steps
        ad = cpu.address(em, st, m, size, 2 if i.base.endswith(".x2") else 1, ".u" in i.base)
    else:
        i.refuse()
    if stores:
        i.refuse("two stores in one bundle")
    stores.append(f"{'wr16' if size == 2 else 'wr32'}(mem + {ad}, {value});")


# ── lists of registers: each has its own word in a line of 32 words, g0 .. g11 in words 0 .. 11, a0 .. a19 in 12 .. 31 ──
def word_of(r):
    return int(r[1:]) + (12 if r[0] == "a" else 0)


def registers_of(i, names):
    if not names or i.cond or len(set(names)) != len(names) or not all(is_reg(r) and r != "sp" for r in names):
        i.refuse()
    return names


@rule("ldm", "stm")
def several(cpu, em, st, i, stores):
    """ldm regs, [sp+n] and stm [sp+n], regs: the line of 64 half-words that holds sp+n"""
    names, m = (i.a[:-1], i.a[-1]) if i.base == "ldm" else (i.a[1:], i.a[0])
    registers_of(i, names)
    if not (is_mem(m) and m[1] == "sp" and isinstance(m[3], int) and not m[4]):
        i.refuse()
    cpu.compiled_modes(st, "a load" if i.base == "ldm" else "a store")
    ad = cpu.address(em, st, m, 128)
    if i.base == "ldm":
        for r in names:
            cpu.write(em, st, r, f"rd32(mem + {ad} + {4 * word_of(r)}u)", LOAD)
        cpu.data_register(st)
    else:
        if stores:
            i.refuse("two stores in one bundle")
        stores.extend(f"wr32(mem + {ad} + {4 * word_of(r)}u, {cpu.value(em, r)});" for r in names)


@rule("pushm", "popm")
def stack(cpu, em, st, i, stores):
    """pushm: into the line at or above sp (bit 0 of sp dropped), sp goes to the line behind it. popm: sp goes 64 back and down to a line,
    and that line is loaded"""
    registers_of(i, i.a)
    cpu.compiled_modes(st, i.base)
    sp = cpu.lvalue(em, "sp")
    push = i.base == "pushm"
    line = f"((({sp} & ~1u) + 63u) & {ADDRESS & ~63}u)" if push else f"(({sp} - 64u) & {ADDRESS & ~63}u)"
    at = em.new("uint32_t", line, "sl")[1]
    ad = em.new("uint32_t", f"{at} * 2u", "ad")[1]
    cpu.checked(em, ad, 128)
    cpu.direct(em, st, "sp", f"({at} + 64u) & {ADDRESS}u" if push else at)
    if push:
        if stores:
            i.refuse("two stores in one bundle")
        stores.extend(f"wr32(mem + {ad} + {4 * word_of(r)}u, {cpu.value(em, r)});" for r in i.a)
    else:
        for r in i.a:
            cpu.write(em, st, r, f"rd32(mem + {ad} + {4 * word_of(r)}u)", LOAD)
        cpu.data_register(st)
