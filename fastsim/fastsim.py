# SPDX-License-Identifier: Apache-2.0
"""A class `Model` that runs a linked program on its translation.

A test tool: it proves nothing. What the translator does not take raises `Unsupported`.

One difference to the instruction set simulator: `run(n)` can stop only where the program jumps backwards or sleeps, so it goes on to the first
such place at or behind the n steps. `cycles()` says where it is. A test that has to look every few cycles cannot be run here."""
import os
import shutil
import threading

import build
import program
import run
import translate

Unsupported = translate.Unsupported
STEP = 2                        # cycles of one step of `run`
STEPS_EXACTLY = False           # `run` goes on to a jump backwards: a test must not look for the moment at which something is there


def library(prog):
    """the compiled translation of a program, kept by the text it is compiled from; {address: why the run ends there}"""
    head, units, _, refused = build.translation(prog)
    folder = os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "fastsim")
    os.makedirs(folder, mode=0o700, exist_ok=True)
    so = os.path.join(folder, build.key(head, units) + ".so")
    if not os.path.exists(so):
        new = f"{so}.{os.getpid()}"
        build.compile_units(head, units, new)
        os.replace(new, so)
    return so, {prog.address(b): why for b, why in refused.items()}


def machine():
    """what is missing to run translated programs here, or None"""
    if not shutil.which(os.environ.get("CC", "gcc")):
        return "there is no C compiler"
    try:
        if not build.vectors():
            return "the processor has no " + (os.environ.get("FASTSIM_VECTORS") or "AVX2") + ", which the translated code needs"
    except OSError:
        return "the processor's features cannot be read (/proc/cpuinfo)"
    return None


class Model:
    """The translation runs in a thread of its own, which waits at a jump backwards or asleep until the host asks for more"""

    def __init__(self):
        self.terminal, self.sim, self.thread, self.state, self.now, self.code = [], None, None, "new", 0, 0

    def load_elf(self, path):
        missing = machine()
        if missing:
            raise Unsupported(missing)
        self.p = program.Program(str(path))
        so, self.refused = library(self.p)
        self.sim = run.Sim(so, str(path))
        return self.p.entry, dict(self.sim.sym)

    def boot(self, entry):
        if entry != self.p.entry:
            raise Unsupported(f"a start at {entry:#x}; the translation starts at {self.p.entry:#x}")
        self.stopped, self.resume, self.target, self.wake_at = threading.Event(), threading.Event(), 0, 0

    def cycles(self):
        return self.now

    def read_words(self, at, n):
        ws = self.sim.words(at, n)
        try:
            import numpy
        except ImportError:
            return ws
        return numpy.array(ws, dtype=numpy.uint32)

    def write_words(self, at, words):
        self.sim.write(at, [int(w) & 0xFFFFFFFF for w in words])

    def write_reg(self, index, value):
        if (index, value) != (2, 1):
            raise Unsupported(f"the host writes register {index} with {value:#x}; only the go (2, 1) is modelled")
        if self.state == "asleep":
            self.state, self.wake_at = "woken", self.now
        else:
            self.sim.go()               # it stays until the program clears it

    # ── the thread of the translation ──
    def _pause(self, state):
        self.state = state
        self.stopped.set()
        self.resume.wait()
        self.resume.clear()

    def _body(self):
        def event(_):
            self._pause("running")
            return self.target

        def wake(_):
            self._pause("asleep")       # until `write_reg` has given a go
            self.sim.s.limit = self.target
            return self.wake_at
        try:
            self.code = self.sim.run(self.target, event, wake)
        except BaseException as e:      # noqa: B902 - to the caller's thread
            self.error = e
        self.state = "ended"
        self.stopped.set()

    def _step(self):
        """the translation on to its next stop"""
        if self.thread is None:
            self.error = None
            self.thread = threading.Thread(target=self._body, daemon=True)
            self.thread.start()
        else:
            self.resume.set()
        self.stopped.wait()
        self.stopped.clear()

    def run(self, n):
        """at least up to n steps further -> 0 if the program goes on or sleeps, else the code of its stop (run.CODES)"""
        if self.state == "ended":
            return self.code
        target = self.now + STEP * n
        if self.state == "asleep":      # no go: only the cycles go on
            self.now = target
            return 0
        self.target = target
        self._step()
        if self.state == "ended":
            return self._end()
        self.now = max(self.sim.s.cycles, target) if self.state == "asleep" else self.sim.s.cycles
        return 0

    def _end(self):
        if self.error:
            raise self.error
        self.now = self.sim.s.cycles
        first = self.p.bundle_at(self.sim.s.pc)
        at = self.p.where(first) if first is not None else f"{self.sim.s.pc:#x}"
        extra = f" (register {self.sim.s.bad:#x})" if self.code == run.IO else ""
        why = f"cycle {self.now}: {run.CODES[self.code]}{extra} at {at}"
        if self.code == run.REFUSED and self.sim.s.pc in self.refused:
            why += f" ({self.refused[self.sim.s.pc]})"
        if self.code in (run.REFUSED, run.IO, run.LOOP):        # what the simulator lacks, not a fault of the program
            raise Unsupported(why)
        self.terminal.append(why)
        return self.code or 1
