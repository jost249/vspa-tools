# SPDX-License-Identifier: Apache-2.0
"""The part of the translator that knows nothing of single instructions: a program (program.py) -> C functions.

Method. The pipeline is not simulated at run time. The translator runs the bundles on names: a stage of the pipeline holds the name of a C
variable, and moving a value one stage on is a renaming. What is known at translation time (the address of the next bundle, the calls and
the loop under way, a jump in its delay slots, the register writes that have not landed, pointers into the vector registers, modes,
precisions) is the key of a basic block; values that live across a jump are copied into the variables of the target block. A loop is
therefore peeled until its key repeats. A target (vector.py, scalar.py) gives the meaning of one bundle; this file has jumps, calls,
returns, loops, blocks and the cycle count.

One C function (a "unit") per called address and state at the call. Registers and memory go through the State; what is under way in the
pipeline at a call or a return is copied through S->pipe, and the state it is in is part of the unit's key, or of the number that the
unit returns (0x100 + exit). So the caller goes on knowing what the callee left. A callee is first translated without any knowledge of
the vector unit: each such thing is a mark that says whose it is, and a callee that only passes marks on (scalar code does) serves every
caller, which puts its own things back in their place. If the callee needs to know one, it is translated for this caller's state. A long
straight stretch is cut into several units, or gcc would take very long.

The core keeps 16 return addresses: a `jsr` beyond that is a stop, as the instruction set simulator stops there too. A function that calls
itself has a unit for every depth at which it is called, so recursion needs nothing else. What looks like recursion to the translator can be
much code that no run goes through (a jump from a callee back into its caller, or through a register to any label): beyond UNROLL bytes of
C for the units inside the recursions of one function, the program is translated again with its recursive calls as stops; after RETRIES
functions, with all recursive calls as stops. A table of function pointers in the data makes every entry a target of every `jsr` to a register.
Where that is more than BUDGET bytes of C or max_units units, the translation is tight: recursive calls are stops and a `jsr` to a register goes
only to addresses that the code holds (another one ends the run with E_JUMP, as for any target that is not known). A cycle of calls that goes through a `jsr` to a
register is a stop: the translator does not know where such a call goes, and nearly all these cycles are calls that no run makes. So is
a call through a register beyond REGISTER_CALLS of them inside each other.

Nothing is guessed. What the translation cannot decide raises Unsupported, and the C code then has a stop at this bundle (E_REFUSED, with
its address): a run that comes there ends. The list `refused` says which bundles these are."""


import sys


class Unsupported(Exception):
    pass


DELAY = 2                                       # delay slots of jmp, jsr, rts
SPLIT = 160                                     # bundles of a straight stretch in one C function
MAX_DEPTH = 16                                  # return addresses that the core keeps
REGISTER_CALLS = 4                              # calls through a register inside each other
UNROLL = 4 << 20                                # of C for the units inside the recursions of one function
RETRIES = 3
BUDGET = 8 << 20                                # of C in all units; beyond, the translation is tight
ROUNDS = 64                                     # of a loop with its count at run time, each with other pointers into the vector registers
MERGE = 32                                      # bundles behind such a loop: its rounds leave it with pointers of their own; the ways join where these are set again
UNIT = 2 << 20                                  # bytes of C of one unit; the ways that are left then are stops
TOTAL = 16 << 20                                # of C in all units; the calls that are left then are stops
WORK = 100 << 20                                # the same with the units that were given up on the way
LOOPS = 8                               # loops of the hardware inside each other (ISS)
PIPE_SLOT, PIPE_SLOTS = 512, 64                 # S->pipe in rt.h
EXIT = 0x100


def unk(v):
    """a mark: this stage holds something of the caller's ("?" and its name), or something that is not kept ("!..."). Else v is the pair
    (C type, C expression), or the C type alone in a list of types"""
    return isinstance(v, str) and v[0] in "?!"


class TooLarge(Exception):
    """not an Unsupported, which would be a stop. args[0]: the function (its bundle) whose recursions have more than UNROLL of units, or None:
    all units are more than BUDGET or max_units"""


class State:
    def __init__(self, pc, static, values):
        self.pc = pc
        self.static = static                    # name -> hashable, or nested tuples
        self.values = values                    # name -> (C type, C expression) or a mark; a missing name: the stage is empty
        self.rounds = ()                        # for each loop under way: how many rounds in a row led here, each to a new state
        self.merge = 0                          # for so many bundles a new block starts now and then: see MERGE

    def copy(self):
        st = State(self.pc, dict(self.static), dict(self.values))
        st.rounds, st.merge = self.rounds, self.merge
        return st

    def key(self):
        return (self.pc, tuple(sorted(self.static.items())),
                tuple(sorted((k, v if unk(v) else v[0]) for k, v in self.values.items())))


class Emitter:
    def __init__(self):
        self.lines, self.decls, self.n = [], [], 0
        self.count = 0                          # cycles of this block before the bundle at hand
        self.const = {}                         # variables that hold a constant
        self.used = set()                       # the paths of the target that this translation went through
        self.vector = False                     # the code has arithmetic on vectors: compiled with more care for speed
        self.regs = set()                       # the registers that this unit reads or writes: only they are loaded and stored

    def new(self, ctype, expr, name="t"):
        self.n += 1
        v = f"{name}_{self.n}"
        self.decls.append(f"{ctype} {v};")
        self.lines.append(f"    {v} = {expr};")
        if expr[-1:] == "u" and expr[:-1].isdigit():
            self.const[v] = int(expr[:-1])
        return (ctype, v)

    def do(self, stmt):
        self.lines.append("    " + stmt)


def control(ins):
    return ins[0] == "rts" or ins[0].split(".")[0] in ("jmp", "jsr")


def jump_registers(program):
    """the registers that a `jmp` or `jsr` of the program goes through"""
    return {a[0] for b in program.bundles if isinstance(b, list) for m, a in b
            if m.split(".")[0] in ("jmp", "jsr") and a and isinstance(a[0], str)}


def loop_of(st):
    return st.static["loop"]


def ctype(t):
    return "L" if t == "Le" else t


class Unit:
    def __init__(self, name):
        self.name, self.code = name, None
        self.exits, self.deps = set(), []       # numbers of the states it returns in; units that it calls
        self.used, self.vector, self.loops = set(), False, 0   # loops: how deep its loops of the hardware nest
        self.refused = {}                       # bundle -> why: the stops in this unit and in those that it calls
        self.calls = 0                          # return addresses that it pushes below itself
        self.ends = set()                       # the last bundles of the loops of the hardware in it and below
        self.deep = {}                          # bundle -> why: calls beyond the return stack. A unit with one is right at its depth only
        self.unfollowed = {}                    # bundle -> why: calls that are not translated because of the calls around them
        self.blocked, self.via = set(), 0       # which calls have to be around it for this to be right: of these bundles; through a register


def translate(program, target, entry, name, **kw):
    """program: program.Program. entry: the bundle where the function starts; stops: bundles at which it returns (the program goes on there
    with another call); traps: bundles that end the run with E_JUMP (code that this translation leaves out).
    refuse: raise Unsupported at once for a bundle without a meaning, no stop in the C code.
    -> (units, paths used, refused bundles). units[0] is `int name(State *S)`; 0: returned (S->pc: the address)."""
    flat = set()                                # the functions whose recursive calls are not unrolled
    tight = False
    while True:
        try:
            return units_of(program, target, entry, name, flat=flat, tight=tight, **kw)
        except TooLarge as e:
            if e.args[0] is None or len(flat) == RETRIES:
                tight = True
            else:
                flat = flat | {e.args[0]}


def units_of(program, target, entry, name, stops=(), traps=(), max_blocks=4000, trace=False, max_units=3000, refuse=False, flat=(), tight=False):
    units, exits, exit_no, busy, failed = {}, [], {}, set(), {}     # units: key -> those built for it
    strict = [1 if refuse else 0]               # > 0: a refused bundle gives up the unit
    stops, traps = set(stops), set(traps)
    target.prepare(program)
    through = jump_registers(program)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 40000))     # a unit is built inside the one that calls it
    started = [0]                               # units begun, for their names
    unrolled = {}                               # function -> bytes of C of the units inside its recursions
    size, work = [0], [0]                       # bytes of C of all units; also of those given up
    path = [(entry, False)]                     # the calls that are being translated: (bundle called, through a register)

    def pipe_slots(values):
        names = sorted(k for k, v in values.items() if not unk(v))
        if len(names) > PIPE_SLOTS:
            raise Unsupported("too much under way at a call")
        return [(k, i * PIPE_SLOT) for i, k in enumerate(names)]

    def exit_of(st):
        key = st.key()[1:]
        if key not in exit_no:
            exit_no[key] = len(exits)
            exits.append((dict(st.static), {k: v if unk(v) else v[0] for k, v in st.values.items()}))
        return exit_no[key]

    def spill(em, st):
        """registers and what is under way, to the State"""
        target.registers(em, st)
        em.do("S->cycles += cycles; cycles = 0;")
        for k, off in pipe_slots(st.values):
            em.do(f"memcpy(S->pipe + {off}, &{st.values[k][1]}, sizeof {st.values[k][1]});")

    def fill(em, types):
        """-> values, read from S->pipe into new variables"""
        out = {k: t for k, t in types.items() if unk(t)}
        for k, off in pipe_slots(types):
            em.n += 1
            var = f"p_{em.n}"
            em.decls.append(f"{ctype(types[k])} {var};")
            em.do(f"memcpy(&{var}, S->pipe + {off}, sizeof {var});")
            out[k] = (types[k], var)
        return out

    def unit(st, root, depth):
        """the unit that starts in this state"""
        key = (st.key(), root)
        deep = key + (depth,)
        called = {b for b, _ in path}
        by_register = sum(r for _, r in path)
        for k in (key, deep):
            for u in units.get(k, ()):
                if ((k == deep or depth + u.calls <= MAX_DEPTH) and not (strict[0] and u.refused)
                        and u.blocked <= called and by_register >= u.via):
                    return u
        if strict[0] and deep in failed:
            raise Unsupported(failed[deep])
        if deep in busy:
            raise Unsupported("a stretch of code that goes into itself")
        if started[0] >= max_units:
            if not tight:
                raise TooLarge(None)
            raise Unsupported("no end: too many units")
        if size[0] > TOTAL or work[0] > WORK:
            if not tight:
                raise TooLarge(None)
            raise Unsupported("too much code in all functions")
        busy.add(deep)
        try:
            started[0] += 1
            u = build_unit(st, root, depth, name if started[0] == 1 else f"{name}_u{started[0]}")
        except Unsupported as e:
            if strict[0]:
                failed[deep] = str(e)
            raise
        finally:
            busy.discard(deep)
        size[0] += len(u.code)
        if size[0] > BUDGET and not tight:
            raise TooLarge(None)
        called = [b for b, _ in path]
        for k in reversed(range(len(called))):          # the innermost call that is a recursion
            if called[k] in called[:k]:
                unrolled[called[k]] = unrolled.get(called[k], 0) + len(u.code)
                if unrolled[called[k]] > UNROLL:
                    raise TooLarge(called[k])
                break
        units.setdefault(deep if u.deep else key, []).append(u)
        return u

    def build_unit(start, root, depth, cname):
        u = Unit(cname)
        start = start.copy()                    # the caller's names of the values are not ours
        em = Emitter()
        blocks = {}                             # key -> (label number, state at its entry)
        todo = []

        def block(st):
            """label of the block that starts in this state; emits the copies of the values into its variables"""
            k = st.key()
            if k not in blocks:
                if len(blocks) >= max_blocks:
                    raise Unsupported("no fixed point: too many blocks")
                n = len(blocks)
                vals = {}
                for slot, v in st.values.items():
                    if unk(v):
                        vals[slot] = v
                    else:
                        em.decls.append(f"{ctype(v[0])} b{n}_{slot};")
                        vals[slot] = (v[0], f"b{n}_{slot}")
                blocks[k] = (n, State(st.pc, dict(st.static), vals))
                blocks[k][1].rounds, blocks[k][1].merge = st.rounds, st.merge
                todo.append(blocks[k])
            n, entry_state = blocks[k]
            moves = [(entry_state.values[s], v) for s, v in st.values.items() if not unk(v) and entry_state.values[s][1] != v[1]]
            tmp = [em.new(ctype(v[0]), v[1], "m") for _, v in moves]        # a parallel copy
            for (dst, _), t in zip(moves, tmp):
                em.do(f"{dst[1]} = {t[1]};")
            return n

        def leave(st, address):
            """return to the host"""
            st = st.copy()
            target.flush(em, st)
            target.epilogue(em, st)
            em.do(f"S->pc = {address};")
            em.do("return 0;")

        def goto(st, round_again=False):
            """`round_again`: the next round of a loop of the hardware, which is no jump"""
            if st.pc in traps:
                em.do("return E_JUMP;")
            elif st.pc in stops:
                leave(st, f"{program.address(st.pc)}u")
            else:
                label = block(st)               # the copies first, then the jump
                if st.pc <= here[0] and not round_again:
                    backwards[label] = st.pc    # a jump backwards: by way of the check below, one for all that go there
                    em.do(f"goto C{label};")
                else:
                    em.do(f"goto B{label};")

        def next_round(st):
            """of a loop that is counted at run time"""
            if st.rounds[-1] > ROUNDS and st.key() not in blocks:
                raise Unsupported(f"a loop with its count at run time whose pointers do not come back within {ROUNDS} rounds")
            goto(st, True)

        def nested(inner, head, tail="}"):
            """what inner() emits, inside head { }"""
            lines, em.lines = em.lines, []
            inner()
            em.lines = lines + [f"    {head}"] + ["    " + x for x in em.lines] + [f"    {tail}"]

        def depends(v, pushed=0):
            u.calls = max(u.calls, v.calls + pushed)
            u.deep.update(v.deep)
            u.unfollowed.update(v.unfollowed)
            u.deps.append(v)
            u.used |= v.used
            u.loops = max(u.loops, v.loops)
            u.ends |= v.ends
            u.refused.update(v.refused)

        def callee_unit(st, to, outer):
            """-> (the unit for a call of bundle `to` in state st, the state it is given, does that have marks). outer: the last
            bundles of the loops of the hardware around the call, if the callee has to know them"""
            exact = st.copy()
            exact.pc = to
            exact.static.update(loop=(), loopsize=None, loopset=False, loopk=None, br=None, outer=outer, code=())
            for k in range(LOOPS):
                exact.values.pop("left%d" % k, None)
            fixed = target.forget(exact)
            if fixed is not None:
                strict[0] += 1
                try:
                    return unit(fixed, False, depth + 1), fixed, True
                except Unsupported:
                    pass
                finally:
                    strict[0] -= 1
            return unit(exact, False, depth + 1), exact, False

        def no_call(st, at, why, into):
            """end the run before the call at bundle `at`"""
            target.registers(em, st)
            em.do(f"S->cycles += cycles; S->pc = {program.address(at)}u;")
            em.do("return E_REFUSED;")
            into[at] = f"{why} at {program.where(at)}"

        def callee_of(st, to, at, by_register):
            """-> (the unit for a call of bundle `to` at bundle `at`, the state it is given, does that have marks), or (None, why, into) for a
            call that is a stop"""
            if to in stops:
                raise Unsupported("a call of a bundle where the run stops")
            if depth == MAX_DEPTH:              # the return stack is full: the ISS stops
                return None, f"a call with {MAX_DEPTH} calls under way", u.deep
            same = [k for k, (b, _) in enumerate(path) if b == to]
            if same and (by_register or any(r for _, r in path[same[-1] + 1:])):
                u.blocked.add(to)
                return None, "recursion through a call to a register", u.unfollowed
            if same and (tight or to in flat):
                u.blocked.add(to)
                return None, "recursion too large to unroll", u.unfollowed
            if by_register and sum(r for _, r in path) >= REGISTER_CALLS:
                u.via = max(u.via, REGISTER_CALLS)
                return None, f"a call through a register inside {REGISTER_CALLS} others", u.unfollowed
            loop, outer = st.static["loop"], st.static["outer"]
            around = outer + tuple(x[1] for x in loop)
            path.append((to, by_register))
            try:
                callee, given, forgotten = callee_unit(st, to, around if outer else ())
                # the hardware counts 8, and the ISS takes no loop that ends where one around it does: a callee that stops there
                if len(around) + callee.loops > LOOPS or callee.ends.intersection(around):
                    callee, given, forgotten = callee_unit(st, to, around)
            finally:
                path.pop()
            depends(callee, 1)
            u.blocked |= callee.blocked - ({to} - {b for b, _ in path})     # what the callee needs, less what this call gives it
            u.via = max(u.via, callee.via - by_register)
            u.loops = max(u.loops, len(loop) + callee.loops)
            if loop and callee.loops:
                em.used.add("loop:through a call")
            em.used.add("jsr:a unit of its own" + (", the vector state of the caller forgotten" if forgotten else ""))
            return callee, given, forgotten

        def returned(st, back, forgotten, numbers):
            """behind the calls of units that return with these numbers, each in its state"""
            loop, outer = st.static["loop"], st.static["outer"]
            keep = {"left%d" % k: st.values["left%d" % k] for k in range(len(loop)) if loop[k][2] is None}
            em.do(f"if (rc < {EXIT}) return rc;")
            target.load(em)
            em.do("switch (rc) {")
            for no in sorted(numbers):
                def cont(no=no):
                    static, types = exits[no]
                    s2 = State(back, dict(static), fill(em, types))
                    if forgotten:
                        s2 = target.remember(st, s2)
                    s2.static.update(loop=loop, br=None, outer=outer, code=())
                    s2.rounds = st.rounds
                    s2.values.update(keep)
                    goto(s2)
                nested(cont, f"case {EXIT + no}: {{")
            em.do("default: return E_JUMP;")
            em.do("}")

        def call(st, to, back, at):
            if to in traps:
                em.do("return E_JUMP;")
                return
            callee, given, forgotten = callee_of(st, to, at, False)
            if callee is None:
                no_call(st, at, given, forgotten)
                return
            spill(em, given)
            em.do(f"rc = {callee.name}(S);")
            returned(st, back, forgotten, callee.exits)

        def call_register(st, value, addresses, back, at):
            """a `jsr` to a register. The targets that are given the same state share the code behind the call"""
            groups, other = {}, []              # what is given -> (state, forgotten, [(address, unit)]); the targets that are stops
            for address in addresses:
                to = program.bundle_at(address)
                if to in traps:
                    other.append((address, None))
                    continue
                try:
                    callee, given, forgotten = callee_of(st, to, at, True)
                except Unsupported as e:
                    other.append((address, e))
                    continue
                if callee is None:
                    other.append((address, (given, forgotten)))
                    continue
                key = (forgotten, tuple(sorted((k, v) for k, v in given.values.items() if not unk(v))))
                groups.setdefault(key, (given, forgotten, []))[2].append((address, callee))

            def stopped(what):
                if what is None:
                    em.do("return E_JUMP;")
                elif isinstance(what, Unsupported):
                    stop(st.copy(), 0, what)
                else:
                    no_call(st, at, *what)
            em.do(f"switch ({value}) {{")
            for address, what in other:
                nested(lambda what=what: stopped(what), f"case {address // 4}u: {{")
            for given, forgotten, members in groups.values():
                def some(given=given, forgotten=forgotten, members=members):
                    spill(em, given)
                    em.do(f"switch ({value}) {{")
                    for address, callee in members:
                        em.do(f"case {address // 4}u: rc = {callee.name}(S); break;")
                    em.do("default: return E_JUMP;")
                    em.do("}")
                    attempt(st, lambda: returned(st, back, forgotten, set().union(*(c.exits for _, c in members))))
                nested(some, " ".join(f"case {address // 4}u:" for address, _ in members) + " {")
            em.do("default: return E_JUMP;")
            em.do("}")

        def split(st):
            """the rest of a straight stretch in a unit of its own"""
            rest = unit(st, root, depth)
            depends(rest)
            u.blocked |= rest.blocked
            u.via = max(u.via, rest.via)
            u.exits |= rest.exits
            spill(em, st)
            em.do(f"return {rest.name}(S);")

        backwards = {}                          # label of a block -> its bundle: the blocks that are reached by a jump backwards

        def checks():
            """on the way of a jump backwards the host gets a turn, when S->limit cycles are over"""
            em.lines = []
            for label, pc in sorted(backwards.items()):
                em.lines.append(f"C{label}:;")
                em.do("if (__builtin_expect(S->cycles + cycles >= S->limit, 0)) {")
                target.registers(em, None)
                em.do(f"S->cycles += cycles; cycles = 0; S->pc = {program.address(pc)}u;")
                em.do("rc = S->event ? S->event(S) : E_LIMIT;")
                em.do("if (rc) return rc;")
                em.do("}")
                em.do(f"goto B{label};")
            return em.lines

        here = [-1]                             # the bundle that is being translated
        target.prologue(em)
        for k, v in fill(em, {k: v if unk(v) else v[0] for k, v in start.values.items()}).items():
            start.values[k] = v
        goto(start)
        head, em.lines = em.lines, []
        body = []

        def stop(st, count, why):
            """end the run before bundle st.pc"""
            if strict[0]:
                raise why
            target.registers(em, st)
            em.do(f"S->cycles += cycles + {count}u; S->pc = {program.address(st.pc)}u;")
            em.do("return E_REFUSED;")
            u.refused[st.pc] = str(why)

        def attempt(st, way):
            """emit one way out of a block; if it is refused, a stop"""
            lines, n, before = em.lines, len(em.lines), st.copy()
            try:
                way()
            except Unsupported as e:
                em.lines = lines
                del em.lines[n:]
                stop(before, 0, e)

        def block_code(n, at):
            st, count, run = at.copy(), 0, 0
            em.lines.append(f"B{n}:;")
            if trace:
                target.trace(em, st, st.pc)
            while True:
                self_mark[:] = [em.lines, len(em.lines), st.copy(), count]
                if trace == "all":                          # the state before every bundle, for lockstep search
                    target.snapshot(em, st.pc, count)
                b = program.bundles[st.pc] if st.pc < len(program.bundles) else None
                pc = here[0] = st.pc
                if b is None or isinstance(b, str):
                    raise Unsupported(b or "no code here")
                b = list(b)
                where = f"{program.where(pc)}"
                if ("loop_begin", ()) in b:
                    b.remove(("loop_begin", ()))
                    if any(m == "set.loop" for m, _ in b):      # the ISS takes it for the set.loop of this begin, or stops
                        raise Unsupported(f"set.loop beside loop_begin at {where}")
                    loop = st.static["loop"]
                    # the loops under way, the outermost first: (first bundle, last bundle, the rounds left and the pointers at the start).
                    # The rounds are counted at translation time as long as the pointers into the vector registers move, or a loop of
                    # four rounds would be translated for every value that they can take; else (None) at run time, in left<depth>
                    size = st.static["loopsize"]
                    if size or not loop or loop[-1][0] != pc:       # else the jump back to the top
                        if not size:
                            raise Unsupported(f"loop_begin without set.loop at {where}")
                        if st.static["loopset"]:
                            raise Unsupported(f"loop_begin right behind set.loop at {where}")
                        end = program.end_of_words(pc, size)
                        if end is None:
                            raise Unsupported(f"a loop that does not end with a word of the program at {where}")
                        if len(st.static["outer"]) + len(loop) == LOOPS:
                            raise Unsupported(f"loops of the hardware nested too deeply at {where}")
                        if loop and end >= loop[-1][1]:
                            raise Unsupported(f"a loop that does not end before the loop around it at {where}")
                        if end in st.static["outer"]:
                            raise Unsupported(f"a loop inside itself through a call, at {where}")
                        u.ends.add(end)
                        k = st.static["loopk"]
                        if k is None:
                            st.values["left%d" % len(loop)] = em.new("uint32_t", target.loop_count(em), "left")
                            loop = loop + ((pc, end, None, None),)
                        else:
                            loop = loop + ((pc, end, k or 65536, target.pointers_of(st)),)
                        st.static.update(loop=loop, loopsize=None)
                        st.rounds = st.rounds[:len(loop) - 1] + (0,)
                        u.loops = max(u.loops, len(loop))
                        em.used.add("loop" if len(loop) == 1 else "loop:nested" if len(loop) == 2 else "loop:nested three deep or more")
                        if end - pc + 1 != size:
                            em.used.add("loop:words of two bundles")
                st.static["loopset"] = any(m == "set.loop" for m, _ in b)        # a later set.loop replaces one that waits (ISS)
                if ("done", ()) in b:
                    if len(b) > 1 or st.static["wq"] or loop_of(st) or st.static["br"]:
                        raise Unsupported(f"done beside something, in a loop or a delay slot, or with a result in flight, at {where}")
                    em.used.add("done")
                    target.registers(em, st)
                    em.do(f"S->cycles += cycles + {count + 1}u; cycles = 0; S->pc = {program.address(pc)}u;")      # `done` takes its cycle
                    em.do(f"rc = S->wake ? S->wake(S) : E_DONE;")
                    em.do("if (rc) return rc;")
                    if not root:
                        raise Unsupported(f"a wake-up from a done inside a call, at {where}")
                    st.pc = program.bundle_at(0)            # the core goes on at address 0, everything else is as it was
                    goto(st)
                    break
                ctrl = [x for x in b if control(x)]
                new_br = None
                try:
                    em.count, em.at = count, program.address(pc)
                    if ctrl:
                        if len(ctrl) > 1 or st.static["br"]:
                            raise Unsupported("a jump in the delay slots of a jump")
                        b.remove(ctrl[0])
                        new_br = target.jump(em, st, *ctrl[0])          # -> (kind, address or "reg"), evaluated before this bundle writes
                    count += 1 + target.bundle(em, st, b)
                    # `jmp gR` sees gR as a bundle before it would: keep what a register that lands now has had (ISS)
                    for k in [k for k in st.values if k.startswith("jprev_")]:
                        del st.values[k]
                    for reg, d in st.static["wq"]:
                        if d == 1 and reg in through:
                            st.values["jprev_" + reg] = target.read(em, reg)
                    target.commit(em, st)
                except Unsupported as e:
                    raise Unsupported(f"{e} at {where}") from None
                run += 1
                st.pc = pc + 1
                br = st.static["br"]
                if new_br:
                    br = (DELAY,) + new_br
                elif br:
                    br = (br[0] - 1,) + br[1:]
                st.static["br"] = br
                loop = st.static["loop"]
                end = bool(loop) and loop[-1][1] == pc
                if br and br[0] == 0:
                    if end:
                        raise Unsupported(f"a jump at the end of a loop, {where}")
                    st.static["br"] = None
                    em.do(f"cycles += {count};")
                    _, kind, dest = br
                    cond = st.values.pop("brc", None)
                    regval = st.values.pop("brt", None)

                    def return_bundle():
                        # the return address is three words behind the word of the jsr, not two bundles behind it: when the two
                        # delay slots share a word, the word behind them is skipped, whatever stands there (ISS)
                        word = program.word_of[st.pc - 1 - DELAY] + 3
                        back = program.first[word] if word < len(program.first) else len(program.bundles)
                        if back != st.pc:
                            if back < st.pc:
                                raise Unsupported(f"a return address that is not behind the delay slots, {where}")
                            em.used.add("jsr:a word skipped")
                        return back

                    def taken(to):
                        """go to bundle `to`"""
                        if kind == "jsr":
                            call(st, to, return_bundle(), st.pc - 1 - DELAY)
                            return
                        if loop and not loop[-1][0] <= to <= loop[-1][1]:     # the ISS keeps the inner loop
                            raise Unsupported(f"a jump out of a loop at {where}")
                        s2 = st.copy()
                        s2.pc = to
                        goto(s2)
                    if kind == "rts":
                        if cond:
                            raise Unsupported(f"conditional rts at {where}")
                        if loop:
                            raise Unsupported(f"rts inside a loop at {where}")
                        if root:
                            leave(st, "0xFFFFFFFFu")
                        else:
                            st.static["code"] = ()
                            no = exit_of(st)
                            u.exits.add(no)
                            spill(em, st)
                            em.do(f"return {EXIT + no};")
                    elif isinstance(dest, str):                 # to a register: "reg", or "reg:" and the address that was put into it
                        if cond:
                            raise Unsupported(f"conditional jump to a register at {where}")
                        if ":" in dest:
                            addresses = [int(dest[4:])]         # should it hold something else, the run ends with E_JUMP
                            em.used.add(f"{kind} to an address that was put into the register")
                        else:
                            addresses = sorted(set(target.code_addresses(program, kind)) | set(() if tight and kind == "jsr" else program.data_targets()))
                        if kind == "jsr":
                            call_register(st, regval[1], addresses, return_bundle(), st.pc - 1 - DELAY)
                        else:
                            em.do(f"switch ({regval[1]}) {{")
                            for address in addresses:
                                nested(lambda address=address: attempt(st, lambda: taken(program.bundle_at(address))), f"case {address // 4}u: {{")
                            em.do("default: return E_JUMP;")
                            em.do("}")
                    else:
                        to = program.bundle_at(dest)
                        if to is None:
                            raise Unsupported(f"a jump into the middle of a word, or to no code, at {where}")
                        if cond:
                            nested(lambda: attempt(st, lambda: taken(to)), f"if ({cond[1]}) {{")
                            goto(st)
                        else:
                            taken(to)
                    break
                if end:
                    if br:
                        raise Unsupported(f"the end of a loop in the delay slots of a jump, {where}")
                    if st.static["loopsize"]:
                        raise Unsupported(f"the end of a loop with a set.loop under way, {where}")
                    em.do(f"cycles += {count};")
                    name = "left%d" % (len(loop) - 1)
                    first, last, k, ptrs = loop[-1]
                    if k is None:
                        left = st.values.pop(name)
                    st.static["loop"] = loop[:-1]
                    if k != 1:
                        again = st.copy()
                        again.pc = first
                        if k is None:
                            again.values[name] = ("uint32_t", f"({left[1]} - 1)")
                        elif target.pointers_of(st) == ptrs or k > 1024:
                            again.values[name] = ("uint32_t", f"{k - 1}u")
                            k = ptrs = None
                        else:
                            k -= 1
                        again.static["loop"] = loop[:-1] + ((first, last, k, ptrs),)
                        if loop[-1][2] is None:
                            again.rounds = again.rounds[:len(loop) - 1] + (again.rounds[len(loop) - 1] + 1,)
                            nested(lambda: attempt(again, lambda: next_round(again)), f"if ({left[1]} > 1) {{")
                        else:
                            goto(again, True)
                    if loop[-1][2] in (None, 1):
                        if k is None and st.rounds[len(loop) - 1] > 1:
                            st.merge = MERGE
                        goto(st)
                    break
                if st.pc in stops:
                    em.do(f"cycles += {count};")
                    leave(st, f"{program.address(st.pc)}u")
                    break
                if st.merge:
                    st.merge -= 1
                    if st.pc % 4 == 0 and not br:
                        em.do(f"cycles += {count};")
                        goto(st)
                        break
                if run >= SPLIT and not loop and not br and trace is not True and st.pc not in traps and (st.key(), root, depth) not in busy:
                    em.do(f"cycles += {count};")
                    split(st)
                    break

        self_mark = []                          # where the bundle at hand began: the lines, their number, the state, the cycles
        written = 0                             # bytes of C of this unit
        while todo:
            em.lines = []
            mine = em.lines
            n, at = todo.pop(0)
            if written > UNIT and not tight:
                raise TooLarge(None)
            try:
                if written > UNIT:              # a jump to a register whose targets are not known goes everywhere; most ways are never run
                    self_mark[:] = [em.lines, 0, at, 0]
                    em.lines.append(f"B{n}:;")
                    self_mark[1] = 1
                    raise Unsupported("too much code in one function")
                block_code(n, at)
            except Unsupported as e:
                em.lines, keep, before, count = self_mark
                del em.lines[keep:]
                stop(before, count, e)
            assert em.lines is mine or em.lines[0] == mine[0]
            body += em.lines
            written += sum(map(len, em.lines))
            work[0] += sum(map(len, em.lines))
        body += checks()
        u.used |= em.used
        u.vector = em.vector
        u.code = "\n".join([f"__attribute__((noinline)) int {cname}(State *S)", "{", "    uint64_t cycles = 0;", "    int rc;"]
                           + ["    " + d for d in target.locals(em) + em.decls] + target.finish(em, head + body) + ["}", ""])
        return u

    static, values = target.entry()
    start = State(entry, static, values)
    start.static.update(loop=(), loopsize=None, loopset=False, loopk=None, br=None, outer=(), code=())
    main = unit(start, True, 0)
    reached, todo = [main], [main]                      # units of translations that were given up are left out
    while todo:
        for v in todo.pop().deps:
            if v not in reached:
                reached.append(v)
                todo.append(v)
    return reached, main.used, {**main.deep, **main.unfollowed, **main.refused}
