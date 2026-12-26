# SPDX-License-Identifier: Apache-2.0
"""Run a compiled program (build.py) from Python."""
import ctypes
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import decode          # noqa: E402

u32, u64 = ctypes.c_uint32, ctypes.c_uint64
CODES = ("returned", "address outside of the data memory", "jump to an unknown address", "limit", "bundle without a meaning", "IP register", "done", "loop count")
OK, MEM, JUMP, LIMIT, REFUSED, IO, DONE, LOOP = range(8)


class State(ctypes.Structure):                  # rt.h
    pass


EVENT = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.POINTER(State))
State._fields_ = [("a", u32 * 20), ("g", u32 * 12), ("sp", u32), ("flags", u32), ("loopn", u32), ("pc", u32), ("bad", u32), ("mem_end", u32), ("mem", ctypes.c_void_p),
                  ("cycles", u64), ("limit", u64), ("now", u64), ("io", ctypes.c_void_p), ("event", EVENT), ("wake", EVENT), ("trace", ctypes.c_void_p), ("host", ctypes.c_void_p),
                  ("room", ctypes.c_uint8 * 32), ("vra", (u32 * 32) * 8), ("pipe", ctypes.c_uint8 * (64 * 512))]


class Host(ctypes.Structure):                   # host.h
    _fields_ = [("go", u32), ("counting", u32), ("latched", u32), ("base", u64), ("latch", u64), ("held", u64), ("log", ctypes.c_void_p), ("room", u64), ("logged", u64)]


class Record(ctypes.Structure):                 # host.h
    _fields_ = [("cycle", u64), ("bundle", u32), ("r", u32 * 34)]


class Sim:
    """A core after its reset, with the program's data in its memory"""
    def __init__(self, so, elf, mem_bytes=None):
        """mem_bytes: of the data memory; else 128 KB, or the 4028 lines that the ISS has for an image that was linked for more"""
        self.lib = ctypes.CDLL(os.path.abspath(so))
        self.lib.fastsim_run.argtypes = [ctypes.POINTER(State)]
        self.room = ctypes.create_string_buffer(ctypes.sizeof(State) + 64)
        self.s = State.from_address(ctypes.addressof(self.room) + -ctypes.addressof(self.room) % 64)
        self.host = Host()
        _, sections, self.sym = decode.read_elf(elf)
        self.data = [(a, b) for _, a, f, b in sections if not f & 4]
        if mem_bytes is None:
            top = max([self.sym.get("__stack", 0)] + [a + len(b) for a, b in self.data])
            mem_bytes = 0x20000 if top <= 0x20000 else 4028 * 128
        self.mem = (ctypes.c_uint8 * mem_bytes)()
        self.s.mem, self.s.mem_end = ctypes.addressof(self.mem), mem_bytes
        self.lib.fastsim_host(ctypes.byref(self.s), ctypes.byref(self.host))
        self.host.go = 1                            # the go that started the core is still there
        for a, b in self.data:
            ctypes.memmove(self.s.mem + a, b, len(b))

    def go(self):
        """the host's go; while the core runs it stays until the program clears it"""
        self.host.go = 1

    def run(self, limit=None, event=None, wake=None):
        """from the reset address on -> a code (CODES). A run that ended is not taken up again. `limit`: the first jump backwards from this
        cycle on ends it. event(sim), with `limit`: called there instead, gives the next limit, or None to end the run. wake(sim): called
        when the core sleeps with no go pending (the host may write the memory then), gives the cycle in which the host writes the go
        (True: as soon as possible), or None for no go (the run ends with E_DONE). A go that is pending at the `done` starts the core again
        without a call"""
        self.s.limit = 2**64 - 1 if limit is None else limit

        def on_event(_):
            new = event(self)
            if new is None:
                return LIMIT
            self.s.limit = new
            return 0
        self.s.event = EVENT(on_event) if event else EVENT()
        def on_wake(_):
            if not self.host.go:
                at = wake(self) if wake else None
                if at is None or at is False:
                    return DONE
                self.s.cycles = max(self.s.cycles, int(at))     # the cycles go on while the core sleeps
                self.go()
            return 0
        self.s.wake = EVENT(on_wake)
        return self.lib.fastsim_run(ctypes.byref(self.s))

    def trace(self, records=1 << 20):
        """of a traced build: keep the state before each bundle (`log`)"""
        self.log_room = (Record * records)()
        self.host.log, self.host.room = ctypes.addressof(self.log_room), records
        self.lib.fastsim_trace(ctypes.byref(self.s))

    def log(self):
        return self.log_room[:min(self.host.logged, self.host.room)]

    def words(self, at, n=1):
        """n words from byte address `at` on (or a symbol)"""
        at = self.sym[at] if isinstance(at, str) else at
        return list((u32 * n).from_buffer(self.mem, at))

    def write(self, at, ws):
        at = self.sym[at] if isinstance(at, str) else at
        (u32 * len(ws)).from_buffer(self.mem, at)[:] = ws

    def state(self):
        s = self.s
        return {"pc": s.pc, "cycles": s.cycles, "a": list(s.a), "g": list(s.g), "sp": s.sp}
