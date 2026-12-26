# SPDX-License-Identifier: Apache-2.0
"""Translate a linked program to C and compile it.

    python3 -I build.py PROGRAM.elf OUT.so [--allow-untested]

The program is translated from its entry on, in the state after a reset. The paths of the translator that this went through are written to
OUT.so.paths; one that covered.txt does not list (no random test went through it) is refused. With --allow-untested it is taken, with a
warning. Bundles without a meaning are listed: a run that comes to one ends there. The C file holds the program in another form: keep it, like
the program, out of the repository. The code uses AVX-512 F, BW, DQ and VL where
the processor has them, else AVX2, with the same results. FASTSIM_VECTORS=avx2 or avx512 chooses.

A compiler gets at most FASTSIM_CC_MEMORY GB of address space (4) and FASTSIM_CC_SECONDS seconds (600); one that needs more ends the
translation with a message. FASTSIM_JOBS (8) compilers run side by side, fewer where they could together take more than half of the memory."""
import hashlib
import os
import resource
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import program         # noqa: E402
import translate       # noqa: E402
import vector          # noqa: E402

# No -march=native, and no contraction of a product and a sum: the result must not depend on the machine that compiled.
VECTORS = {"avx512": ("avx512f", "avx512bw", "avx512dq", "avx512vl"), "avx2": ("avx2",)}        # the features that the processor and gcc need, the better first
CFLAGS = ["-ffp-contract=off", "-frounding-math", "-fno-math-errno", "-fPIC", "-Wall", "-Werror",
          "-Wno-unused-label", "-Wno-unused-function", "-Wno-unused-but-set-variable", "-Wno-unused-variable", "-Wno-maybe-uninitialized"]
MEMORY = int(float(os.environ.get("FASTSIM_CC_MEMORY", "4")) * (1 << 30))         # bytes for one compiler: a function of several MB of C can take a hundred GB
SECONDS = int(os.environ.get("FASTSIM_CC_SECONDS", "600"))                         # for one compiler
UNIT = 5 << 20                                  # bytes of C of one unit, beyond which the compiler is not even started
COVERED = os.path.join(HERE, "covered.txt")
MAIN = '#include "host.h"\nint kernel(State *S);\n' \
       'int fastsim_run(State *S) { uint32_t old = fz_enter(); int rc = kernel(S); fz_leave(old); return rc; }\n' \
       'void fastsim_host(State *S, Host *h) { S->host = h; S->io = host_io; }\n' \
       'void fastsim_trace(State *S) { S->trace = host_trace; }\n'


def vectors():
    """the vector instructions to translate for: those of FASTSIM_VECTORS, or the first of VECTORS that this processor has. None: it has none of them"""
    chosen = os.environ.get("FASTSIM_VECTORS")
    if chosen and chosen not in VECTORS:
        raise translate.Unsupported(f"FASTSIM_VECTORS is {chosen}; there is {' and '.join(VECTORS)}")
    with open("/proc/cpuinfo") as f:
        has = set(f.read().split())
    return next((v for v, needs in VECTORS.items() if chosen in (None, "", v) and has.issuperset(needs)), None)


def flags():
    """of gcc; without a processor that can run the result, for AVX-512"""
    return ["-m" + x for x in VECTORS[vectors() or "avx512"]] + CFLAGS


def covered():
    if not os.path.exists(COVERED):
        return set()
    return {x.strip() for x in open(COVERED) if x.strip() and not x.startswith("#")}


def note(paths):
    """add paths to covered.txt: a random test calls it (--covered) with those of its programs, when all were equal to the ISS"""
    text = "# The paths of the translator that random programs went through with the same results as on the ISS (bench/random_*.py --covered).\n"
    text += "# A path is a form with a kind of operands, a mode or a way of the control flow, not every combination of them.\n"
    text += "".join(p + "\n" for p in sorted(covered() | set(paths)))
    with open(COVERED, "w") as f:
        f.write(text)


def translation(prog, entry=None, allow_untested=False, target=None, **kw):
    """-> (the header of the units, the units, paths used, refused bundles). entry: a byte address"""
    t = target or vector.Target()
    units, used, refused = translate.translate(prog, t, prog.bundle_at(prog.entry if entry is None else entry), "kernel", **kw)
    new = used - covered()
    if new and not allow_untested:
        raise translate.Unsupported("never compared with the ISS: " + "; ".join(sorted(new)))
    return '#include "rt.h"\n' + t.constants() + "".join(f"int {u.name}(State *S);\n" for u in units), units, used, refused


def level(unit):
    """kernels for speed, the rest for a short compile; FASTSIM_OPT overrides both"""
    return os.environ.get("FASTSIM_OPT") or ("-O2" if unit.vector else "-O1")


def limits():
    """of a compiler and what it starts; the time of the processor also ends one whose caller was killed"""
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def compiler(args):
    """one run under the limits, in a process group of its own, of which nothing is left when this returns or raises"""
    p = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, start_new_session=True, preexec_fn=limits)
    try:
        said = p.communicate(timeout=SECONDS)[1]
    except subprocess.TimeoutExpired:
        raise translate.Unsupported(f"the compiler took more than {SECONDS} s (FASTSIM_CC_SECONDS)") from None
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()
    if p.returncode:
        if any(x in said for x in ("memory exhausted", "out of memory", "Cannot allocate memory", "failed to map segment", "bad_alloc", "Killed", "terminated")) or not said.strip():
            raise translate.Unsupported(f"the compiler came to its limit of {MEMORY / (1 << 30):g} GB (FASTSIM_CC_MEMORY) or {SECONDS} s (FASTSIM_CC_SECONDS)")
        raise RuntimeError(f"the compiler failed ({p.returncode}): " + said[-1500:])


def side_by_side():
    """compilers at a time: together they may take half of the memory of the machine"""
    room = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") // 2
    return max(1, min(int(os.environ.get("FASTSIM_JOBS", "8")), room // MEMORY))


def compile_units(head, units, out, jobs=None):
    """C files of units, compiled side by side, then linked"""
    jobs = min(jobs or side_by_side(), side_by_side())
    cc = os.environ.get("CC", "gcc")
    options = flags()
    large = max(units, key=lambda u: len(u.code))
    if len(large.code) > UNIT:
        raise translate.Unsupported(f"a function of {len(large.code) >> 20} MB of C is too large for the compiler")
    files, size = [[]], 0
    for u in sorted(units, key=lambda u: (level(u), -len(u.code))):     # small units together: gcc starts and reads rt.h once
        if files[-1] and (size + len(u.code) > 60000 or level(files[-1][0]) != level(u)):
            files.append([])
            size = 0
        files[-1].append(u)
        size += len(u.code)
    with tempfile.TemporaryDirectory(prefix="fastsim-", dir=os.path.dirname(os.path.abspath(out))) as tmp:
        with open(os.path.join(tmp, "units.h"), "w") as f:
            f.write(head)
        work = [("main", MAIN, "-O2")] + [(f"u{i}", '#include "units.h"\n' + "".join(u.code for u in us), level(us[0])) for i, us in enumerate(files) if us]

        def one(w):
            name, text, opt = w
            c = os.path.join(tmp, name + ".c")
            with open(c, "w") as f:
                f.write(text)
            compiler([cc, opt, *options, "-I", HERE, "-c", c, "-o", c[:-1] + "o"])
            return c[:-1] + "o"

        with ThreadPoolExecutor(jobs) as pool:
            objects = list(pool.map(one, work))
        compiler([cc, "-shared", *objects, "-o", out])


def key(head, units):
    """of a compiled library: the C text, the headers and the flags"""
    text = head + "".join(level(u) + u.code for u in units) + "".join(open(os.path.join(HERE, h)).read() for h in ("rt.h", "host.h", "avx2.h")) + " ".join(flags())
    return hashlib.sha256(text.encode()).hexdigest()[:20]


def build(prog, out, jobs=None, **kw):                  # trace="all": the state before every bundle to S->trace (bench/)
    """-> (paths used, refused bundles). `prog`: a program.Program or the path of a linked program"""
    if isinstance(prog, str):
        prog = program.Program(prog)
    head, units, used, refused = translation(prog, **kw)
    with open(os.path.splitext(out)[0] + ".c", "w") as f:               # to read; the units are compiled in smaller files
        f.write(head + "".join(u.code for u in units))
    compile_units(head, units, out, jobs)
    with open(out + ".paths", "w") as f:
        f.write("".join(u + "\n" for u in sorted(used)))
    return used, {prog.where(b): why for b, why in sorted(refused.items())}


def main(argv):
    args = [a for a in argv if not a.startswith("--")]
    if len(args) != 2:
        raise SystemExit(__doc__)
    try:
        used, refused = build(args[0], args[1], allow_untested="--allow-untested" in argv)
    except translate.Unsupported as e:
        raise SystemExit(f"refused: {e}")
    if new := used - covered():
        print(f"WARNING: {len(new)} of {len(used)} paths of the translator were never compared with NXP's simulator, the results may be wrong: "
              + "; ".join(sorted(new)), file=sys.stderr)
    for where, why in refused.items():
        print(f"stops at {where}  ({why})")
    print(f"{len(used)} paths, {len(refused)} bundles without a meaning -> {args[1]}")


if __name__ == "__main__":
    main(sys.argv[1:])
