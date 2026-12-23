/-
The timing / hazard rules. Every rule has a stable id documented in docs/RULES.md
(statement, evidence tier and source, what is checked, known limits).

Rules marked "trace" run on the unrolled traces of `Timing/Trace.lean` and never
look across a barrier; rules marked "static" look at the bundle list.
-/
import VspaModel.Basic
import VspaModel.Timing.Classify
import VspaModel.Timing.Trace
import Std.Data.HashMap

namespace Vspa.Timing
open Vspa.Sx

inductive Look where
  | unknown
  | empty
  | bundle (i : Nat)

structure Ctx where
  p        : Prog
  els      : Array El
  segStart : Array Nat
  clean    : Array Bool

def mkCtx (p : Prog) (t : Trace) : Ctx := Id.run do
  let n := t.els.size
  let mut seg : Array Nat := Array.replicate n 0
  let mut clean : Array Bool := Array.replicate n false
  let mut cur := 0
  let mut isClean := true
  for h : k in [0:n] do
    match t.els[k] with
    | .barrier _ => cur := k + 1; isClean := false
    | .b _ => pure ()
    seg := seg.set! k cur
    clean := clean.set! k isClean
  return ⟨p, t.els, seg, clean⟩

def Ctx.size (c : Ctx) : Nat := c.els.size
def Ctx.idx? (c : Ctx) (pos : Nat) : Option Nat := c.els[pos]?.bind El.idx?
def Ctx.info (c : Ctx) (i : Nat) : BInfo := c.p.info[i]!
def Ctx.line (c : Ctx) (i : Nat) : Nat := c.p.line i

/-- Element `d` bundles before `pos`, respecting barriers. Before a clean trace
start the pipeline is empty. -/
def Ctx.back (c : Ctx) (pos d : Nat) : Look :=
  if d > pos then (if c.clean[pos]! then .empty else .unknown)
  else
    let q := pos - d
    if q < c.segStart[pos]! then .unknown
    else match c.els[q]! with
      | .b i => .bundle i
      | .barrier _ => .unknown

def Ctx.fwd (c : Ctx) (pos d : Nat) : Look :=
  let q := pos + d
  if q ≥ c.size then .unknown
  else if c.segStart[q]! != c.segStart[pos]! then .unknown
  else match c.els[q]! with
    | .b i => .bundle i
    | .barrier _ => .unknown

def Ctx.backHas (c : Ctx) (pos d : Nat) (f : BInfo → Bool) : Bool :=
  match c.back pos d with
  | .bundle i => f (c.info i)
  | _ => false

structure Out where
  diags : Array Diag := #[]

abbrev RM := StateM Out

def report (c : Ctx) (i : Nat) (rule : String) (sev : Severity) (msg : String) : RM Unit :=
  modify fun o => { o with diags := o.diags.push ⟨c.p.file, c.line i, rule, sev, msg⟩ }

def issNote : String := "ISS-measured"
def oracleT : String := "ISS-measured 2026-12-20"

/-! ### T1 — `rd` → AU op takes the snapshot of bundle K−2 -/

def ruleT1 (c : Ctx) : RM Unit := do
  let n := c.size
  -- newest rd position (any port) at or before each position, within the segment
  let mut lastRd : Array (Option Nat) := Array.replicate n none
  let mut cur : Option Nat := none
  let mut seg := 0
  for k in [0:n] do
    if c.segStart[k]! != seg then seg := c.segStart[k]!; cur := none
    match c.idx? k with
    | some i => if !(c.info i).rdPorts.isEmpty then cur := some k
    | none => cur := none
    lastRd := lastRd.set! k cur
  -- prefix count of AU/SAU ops, for the dead-rd rule
  let mut opPre : Array Nat := Array.replicate (n + 1) 0
  for k in [0:n] do
    let isOp := match c.idx? k with
      | some i => (c.info i).auOp || (c.info i).sauOp
      | none => false
    opPre := opPre.set! (k + 1) (opPre[k]! + if isOp then 1 else 0)
  let opsIn (a b : Nat) : Nat := -- ops at positions a..b inclusive
    if a > b then 0 else opPre[Nat.min (b + 1) n]! - opPre[Nat.min a n]!
  -- op without a usable snapshot, and snapshot reuse
  let mut consumedBy : Std.HashMap Nat Nat := {}
  for k in [0:n] do
    let some i := c.idx? k | continue
    let bi := c.info i
    if !(bi.auOp || bi.sauOp) then continue
    let what := if bi.auOp then "AU op" else "SAU op"
    let snap : Option Nat :=
      if k ≥ 2 && k - 2 ≥ c.segStart[k]! then lastRd[k - 2]! else none
    match snap with
    | some q =>
      match consumedBy.get? q with
      | some k0 =>
        let qi := (c.idx? q).getD 0
        let i0 := (c.idx? k0).getD 0
        report c i "T1-rd-reuse" .warning
          s!"this {what} reuses the rd snapshot of line {c.line qi}, which the op at line {c.line i0} already consumed: no new rd sits exactly 2 bundles earlier (an op in bundle K takes the newest rd of bundle ≤ K-2; {issNote})"
      | none => consumedBy := consumedBy.insert q k
    | none =>
      if c.clean[k]! then
        let near := (List.range 2).findSome? fun d =>
          if d ≤ k then (match c.back k d with
            | .bundle j => if !(c.info j).rdPorts.isEmpty then some (d, j) else none
            | _ => none) else none
        let msg := match near with
          | some (d, j) => s!"the rd at line {c.line j} is only {d} bundle(s) before this {what}; an op in bundle K takes the rd snapshot of bundle K-2, so this op (before the first usable rd of the function) computes on stale S registers ({issNote})"
          | none => s!"no rd precedes this {what} (an op in bundle K takes the rd snapshot of bundle K-2; {issNote})"
        report c i "T1-op-before-first-rd" .warning msg
  -- per port: an rd that is overwritten before any op consumed it
  -- (only while the rd stream goes on: the next rd must itself be consumed, so
  -- trailing over-reads at a loop exit are not reported)
  for port in [0:3] do
    -- rd positions per segment
    let mut rds : Array (Nat × Nat) := #[]   -- (segment, position)
    for k in [0:n] do
      let some i := c.idx? k | continue
      if (c.info i).rdPorts.contains port then rds := rds.push (c.segStart[k]!, k)
    for t in [0:rds.size] do
      if t + 1 ≥ rds.size then continue
      let (sg, r) := rds[t]!
      let (sg2, r2) := rds[t+1]!
      if sg != sg2 then continue
      let nextEnd : Nat :=
        if t + 2 < rds.size && rds[t+2]!.1 == sg then rds[t+2]!.2 + 1 else n - 1
      if opsIn (r + 2) (r2 + 1) == 0 && opsIn (r2 + 2) nextEnd > 0 then
        let ri := (c.idx? r).getD 0
        let i2 := (c.idx? r2).getD 0
        report c ri "T1-rd-dead" .warning
          s!"rd S{port} here is overwritten by the rd S{port} at line {c.line i2} before any AU/SAU op consumes it (an op in bundle K takes the rd of bundle K-2; {issNote})"

/-! ### T2 — AU op → `wr` exactly K+4; SAU op → `wr.fn` K+2 -/

/-- `nco` (the SAU's NCO step) in this bundle. -/
def hasNco (b : Bundle) : Bool :=
  b.insns.any fun ins => (splitMnemonic ins.mnemonic).1 == "nco" && ins.operands.isEmpty

/-- The AU result register V holds the result of the newest op whose 4-cycle
latency has elapsed: a `wr` in bundle J writes the result of the newest AU op in a
bundle ≤ J−4 (in a dense schedule that is exactly J−4; with idle
bundles in between, a later wr still sees the same result — some kernels rely
on it). Two `wr` catching the same op, or a `wr` with no op before it, are flagged;
an op that no `wr` catches before V moves on is reported as info. -/
def ruleT2 (c : Ctx) : RM Unit := do
  let n := c.size
  -- newest AU op / SAU op position at or before each position, within the segment
  let mut lastOp : Array (Option Nat) := Array.replicate n none
  let mut lastSau : Array (Option Nat) := Array.replicate n none
  let mut curO : Option Nat := none
  let mut curS : Option Nat := none
  let mut seg := n + 1
  for k in [0:n] do
    if c.segStart[k]! != seg then seg := c.segStart[k]!; curO := none; curS := none
    if let some i := c.idx? k then
      if (c.info i).auOp || (c.info i).clrAu then curO := some k
      if (c.info i).sauOp || hasNco c.p.bundles[i]! then curS := some k
    lastOp := lastOp.set! k curO
    lastSau := lastSau.set! k curS
  let before (arr : Array (Option Nat)) (k d : Nat) : Option Nat :=
    if k ≥ d && k - d ≥ c.segStart[k]! then arr[k - d]! else none
  let mut caught : Std.HashMap Nat Nat := {}
  for k in [0:n] do
    let some i := c.idx? k | continue
    let bi := c.info i
    if bi.wrAU then
      match before lastOp k 4 with
      | some q =>
        let qi := (c.idx? q).getD 0
        match caught.get? q with
        | some k0 =>
          let i0 := (c.idx? k0).getD 0
          let mode (b : Bundle) : String := ((b.insns.find? fun ins =>
            (splitMnemonic ins.mnemonic).1 == "wr").map (·.mnemonic)).getD ""
          -- writing a cleared accumulator (clr.au) more than once is the idiom for zeroing
          -- several registers, not a scheduling slip
          if mode c.p.bundles[i]! == mode c.p.bundles[i0]! && !(c.info qi).clrAu then
          report c i "T2-wr-dup" .warning
            s!"this wr writes the result of the AU op at line {c.line qi} again (the wr at line {c.line i0} already did, same mode): a wr in bundle J writes the newest op of a bundle ≤ J-4, so in a dense schedule each wr sits exactly 4 bundles after its op. Legitimate only if V is wider than one write (e.g. two half-line writes) ({issNote})"
        | none =>
          caught := caught.insert q k
          -- the op caught is followed by an accumulating op: V is a partial sum
          match c.fwd q 1 with
          | .bundle j1 =>
            if (c.info j1).accOp && q + 1 ≤ k - 4 + 3 then
              report c i "T2-wr-partial" .warning
                s!"this wr writes an intermediate accumulator: the AU op it catches (line {c.line qi}, the newest op ≥ 4 bundles back) is continued by the rmac/cmac/mafac at line {c.line j1}; the chain's last op is usually what a wr should catch ({issNote})"
          | _ => pure ()
      | none =>
        if c.clean[k]! then
          report c i "T2-wr-before-first-op" .warning
            s!"no AU op of this function is 4 or more bundles before this wr: it writes pipeline junk — fine in a software-pipeline prolog if the register is overwritten later ({issNote})"
    if bi.wrSAU then
      if !(c.backHas k 2 (·.sauOp) || match c.back k 2 with | .bundle j => hasNco c.p.bundles[j]! | _ => false) then
        match before lastSau k 2 with
        | some q =>
          -- an `nco` result stays until the next SAU result (🧪 ISS: wr.fn at +2, +3, +4)
          let isNco := match c.idx? q with | some j => hasNco c.p.bundles[j]! | none => false
          if !isNco then
            report c i "T2-sau-wr" .warning
              s!"wr.fn is not exactly 2 bundles after an SAU op (newest: line {c.line ((c.idx? q).getD 0)}); SAU latency is 2 (ISA 03f §4.14.2-3); whether SAUout persists like V is unverified (it does for nco, ISS)"
        | none =>
          if c.clean[k]! then
            report c i "T2-sau-wr" .warning
              "no SAU op (rcp/rrt/srt/padd/nco) 2 or more bundles before this wr.fn: it writes junk — fine in a prolog if overwritten later (SAU latency 2, ISA 03f §4.14.2-3)"
  -- ops whose result is never written nor accumulated
  for k in [0:n] do
    let some i := c.idx? k | continue
    if !(c.info i).auOp || caught.contains k then continue
    let consumed :=
      (match c.fwd k 1 with | .bundle j => (c.info j).accOp | _ => false) ||
      (match c.fwd k 4 with | .bundle j => (c.info j).fbOp | _ => false)
    if consumed then continue
    -- is V overwritten by a later op inside the known trace?
    let mut q := k + 1
    let mut next : Option Nat := none
    while q < n && c.segStart[q]! == c.segStart[k]! do
      if let some j := c.idx? q then
        if (c.info j).auOp then next := some q; break
      q := q + 1
    if let some q2 := next then
      let j2 := (c.idx? q2).getD 0
      report c i "T2-op-no-wr" .info
        s!"no wr catches the result of this AU op before the op at line {c.line j2} replaces it in V (a wr in bundle J writes the newest op of a bundle ≤ J-4; {issNote})"

/-! ### T3 — load pipeline: lands 3 bundles after `ld`, single data register -/

structure Landing where
  /-- Trace position where the data reaches the data register (ld + 3). -/
  pos : Nat
  /-- Bundle index of the ld. -/
  ld : Nat
  vector : Bool
  commits : Nat
  /-- Registers already loaded from this landing. -/
  regs : List Nat := []
  deriving Inhabited

/-- Commits are matched to landings by time: a commit in bundle C reads the
newest landing at or before C. Legitimate code commits one landing several
times (h2l/l2h splits) and issues loads it never commits (pointer bumps), so
neither is flagged alone. A *lost* landing (no commit) right next to a landing
that is committed twice is the signature of a commit one bundle off, or of a
second ld overwriting the first one's data (single data register). -/
def ruleT3 (c : Ctx) : RM Unit := do
  let n := c.size
  let mut seg := n + 1
  let mut lands : Array Landing := #[]
  let mut known := false
  let mut all : Array (Array Landing) := #[]
  for k in [0:n] do
    if c.segStart[k]! != seg then
      all := all.push lands
      lands := #[]
      seg := c.segStart[k]!
      known := c.clean[k]!
    let some i := c.idx? k | continue
    let bi := c.info i
    match c.back k 3 with
    | .bundle j =>
      let bj := c.info j
      if bj.vload || bj.sload.isSome then
        lands := lands.push ⟨k, j, bj.vload, if bj.vload then 0 else 1, []⟩
        known := true
    | _ => pure ()
    if !bi.commits.isEmpty then
      if lands.isEmpty then
        if known then
          report c i "T3-commit-before-first-ld" .warning
            s!"no ld of this function has landed before this commit, so it writes junk into the VRA — fine in a software-pipeline prolog if the register is overwritten later (a ld's data reaches the data register 3 bundles after the ld; {issNote})"
      else
        let l := lands[lands.size - 1]!
        if !l.vector && lands.any (·.vector) then
          report c i "T3-scalar-ld-data" .warning
            s!"commits the load data after the scalar load at line {c.line l.ld}: that load brought its own memory line into the data register, the line of the vector ld before it is gone (measured on the ISS and on one board, 2026-12-23)"
        -- a commit that re-reads an old, already committed landing while a ld is
        -- in flight most likely was meant for that ld (one bundle too early)
        let pend : Option Nat := [1, 2].findSome? fun d =>
          match c.back k d with
          | .bundle j => if (c.info j).vload then some j else none
          | _ => none
        if let some j := pend then
          if l.vector && bi.commits.any l.regs.contains && k - l.pos > 3 then
            report c i "T3-commit-stale" .error
              s!"this commit re-reads the data of the ld at line {c.line l.ld} (landed {k - l.pos} bundles ago and already loaded into this register) while the ld at line {c.line j} is still in flight: a ld's data reaches the data register exactly 3 bundles after the ld ({issNote})"
        lands := lands.modify (lands.size - 1) fun l => { l with commits := l.commits + bi.commits.length, regs := l.regs ++ bi.commits }
  all := all.push lands
  for ls in all do
    for t in [0:ls.size] do
      let l := ls[t]!
      if !l.vector || l.commits > 0 then continue
      let nbs := (if t + 1 < ls.size then [ls[t+1]!] else []) ++ (if t > 0 then [ls[t-1]!] else [])
      match nbs.find? (fun m => m.vector && m.commits ≥ 2) with
      | some m =>
        report c l.ld "T3-ld-lost" .error
          s!"the data of this ld is never committed (it lands 3 bundles later and the next ld overwrites it), while the neighbouring ld at line {c.line m.ld} is committed {m.commits} times: a ld.<Rmode> is probably one bundle off — the load path is one data register, not a FIFO ({issNote}; ISA 03c §4.8.3.1)"
      | none => pure ()

/-! ### T5 — mode lead time; T7/T8 — pointer-dependent same-bundle hazards -/

/-- T5: oracle 🧪 ISS 2026-12-20 (oracle/probe_timing.py): a mode set costs no stall at any
lead time d = 0..4 (cycles = bundles); `set.Smode` applies to an rd in its own bundle,
`set.prec` does not (the rd reads with the old precision, from d = 1 the new one), and Vprec
is latched at the op's rd. -/
def ruleT5 (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let bi := c.info i
    if bi.setPrec && !bi.rdPorts.isEmpty then
      report c i "T5-prec-same-bundle" .info
        s!"set.prec beside an rd: this rd still reads with the old S/V precision (the new one applies from the next bundle, and Vprec is latched at the rd); the set.Smode rule is different — it does apply in its own bundle ({oracleT})"

def regsOfHalfPtr (h : Int) : List Nat :=
  let h := h % 512
  let r := (h / 64).toNat % 8
  if h % 64 == 0 then [r] else [r, (r + 1) % 8]

def rulePtr (c : Ctx) : RM Unit := do
  let mut ptr : Array (Option Int) := Array.replicate 5 none
  let mut incr : Array (Option Int) := Array.replicate 5 none
  for k in [0:c.size] do
    match c.els[k]! with
    | .barrier _ =>
      ptr := Array.replicate 5 none; incr := Array.replicate 5 none
    | .b i =>
      let bi := c.info i
      -- T7: wr and st of the same register in one bundle
      if bi.wrAU && bi.vstore then
        if let (some v, some s) := (ptr[3]!, ptr[4]!) then
          if regsOfHalfPtr v == [(s % 8).toNat] then
            report c i "T7-wr-st" .warning
              s!"st reads R{(s % 8).toNat} (rSt) in the same bundle as the wr into it (rV = {v}); the st stores the OLD contents, wr → st needs ≥ 1 bundle for the new ones ({issNote})"
      -- T8: ld.<Rmode> commit and rd of the same register in one bundle
      for r in bi.commits do
        for port in bi.rdPorts do
          if let some h := ptr[port]! then
            if (regsOfHalfPtr h).contains r then
              report c i "T8-ld-rd-same-bundle" .info
                s!"rd S{port} reads R{r} (rS{port} = {h}) in the same bundle as the commit into R{r}; the rd sees the state from before the bundle ({issNote})"
      -- post-access increments
      let step (p : Ptr) (a : Array (Option Int)) : Array (Option Int) :=
        if incr[p]! == some 0 then a else a.set! p none
      for port in bi.rdPorts do ptr := step port ptr
      if bi.wrAU || bi.wrSAU then ptr := step 3 ptr
      if bi.vstore then ptr := step 4 ptr
      -- sets take effect from the next bundle
      for (p, v) in bi.ptrSets do
        ptr := ptr.set! p (v.map fun x => if p == 4 then x % 8 else x % 512)
      for (p, v) in bi.incrSets do
        incr := incr.set! p v
      if bi.fillV then ptr := step 3 ptr

/-! ### T17-vptr-cancel — `fill` / `mv.w [rV]` beside `set.VRAptr` of another port -/

/-- A `fill.*` or `mv.*` that writes through rV (`fill.w [rV], gX`, `mv.w [rV], gX`). -/
def writesThroughRV (b : Bundle) : Bool :=
  b.insns.any fun ins =>
    let (stem, sfx) := splitMnemonic ins.mnemonic
    (stem == "fill" || (stem == "mv" && !sfx.isEmpty)) &&
      ((lowerS (ins.operands.headD "")).toList.filter (· != ' ')) == "[rv]".toList

def portName (p : Nat) : String :=
  match p with
  | 0 => "rS0" | 1 => "rS1" | 2 => "rS2" | 3 => "rV" | _ => "rSt"

/-- Is rV used (a write through it: `fill`, `mv.* [rV]`, `wr`) after bundle position `k` before a
`set.VRAptr rV` resets it? The end of what the trace sees counts as a use. -/
def rvUsedLater (c : Ctx) (k : Nat) : Bool := Id.run do
  for d in [1:c.size + 1] do
    match c.fwd k d with
    | .bundle j =>
      let bj := c.info j
      if writesThroughRV c.p.bundles[j]! || bj.wrAU || bj.wrSAU then return true
      if bj.ptrSets.any (·.1 == 3) then return false
    | _ => return true
  return true

/-- With a `set.VRAptr` of another port in the bundle, `fill.w` / `mv.w [rV]` do not post-increment rV
on the ISS (🧪 2026-12-22, tests/machine/vspa/vptr.sx), but do on the chip (✅ one board, 2026-12-22).
The machine stops there (`Machine.vCancel`). -/
def ruleVptr (c : Ctx) : RM Unit := do
  -- rV's increment where the trace knows it (`set.VRAincr rV`, `clr.VRA` → 0): with 0 the lost
  -- post-increment changes nothing
  let mut incrV : Option Int := none
  for k in [0:c.size] do
    if (c.idx? k).isNone then
      incrV := none
      continue
    let some i := c.idx? k | continue
    let b := c.p.bundles[i]!
    let bi := c.info i
    let others := bi.ptrSets.filter (·.1 != 3)
    if writesThroughRV b && !others.isEmpty && !(bi.ptrSets.any (·.1 == 3)) && incrV != some 0 &&
        rvUsedLater c k then
      let names := ", ".intercalate (others.map fun (p, _) => portName p)
      report c i "T17-vptr-cancel" .error
        s!"set.VRAptr {names} in the same bundle as a write through rV (fill / mv.w [rV]): ISS and silicon differ: on the ISS rV loses its post-increment and the next write through rV hits the same place, on the chip it steps; move the set.VRAptr to its own bundle (measured 2026-12-22)"
    if b.insns.any (fun ins => lowerS ins.mnemonic == "clr.vra") then incrV := some 0
    for (p, v) in bi.incrSets do
      if p == 3 then incrV := v

/-! ### T17-vptr-twice — two `set.VRAptr` of one port in a bundle -/

/-- 🧪 ISS 2026-12-22 (Machine.ptrTwice): two `set.VRAptr` (also `setA` / `setB`) of one port in a
bundle trap, with equal values too. The assembler takes them. A `mv.VRAptr` beside a `set.VRAptr`,
or two of them, run. -/
def ruleVptrTwice (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let sets := c.p.bundles[i]!.insns.filter fun ins =>
      let (stem, sfx) := splitMnemonic ins.mnemonic
      stem == "set" && sfx.any (lowerS · == "vraptr")
    let ports := sets.foldl (fun l ins => l ++ (addInsn {} ins).ptrSets.map (·.1)) []
    if let some p := ports.find? fun p => ports.count p > 1 then
      report c i "T17-vptr-twice" .error
        s!"two set.VRAptr of {portName p} in one bundle: the ISS traps, with equal values too; keep one of them (ISS-measured 2026-12-22)"

/-! ### T17-vincr-twice — two `set.VRAincr` of one port in a bundle -/

/-- 🧪 ISS 2026-12-22 (Machine.incrTwice): of two `set.VRAincr` of one port the one in slot B wins. The
assembler puts the first of two plain `set.VRAincr` there, so the first one in the text wins, against
the usual reading. Not reported when both values are known and equal. -/
def ruleVincrTwice (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let sets := (c.info i).incrSets
    if let some (p, _) := sets.find? fun (p, v) => sets.any fun (q, w) => p == q && (v != w || v.isNone) &&
        (sets.filter (·.1 == p)).length > 1 then
      report c i "T17-vincr-twice" .warning
        s!"two set.VRAincr of {portName p} in one bundle: the one in slot B wins (the first one, if neither names a slot); keep one of them (ISS-measured 2026-12-22)"

/-! ### T17-vincr-same — `fill` / `mv.w [rV]` beside `set.VRAincr rV` -/

/-- The write through rV steps by the increment its own bundle sets on the ISS (🧪 2026-12-22,
tests/machine/vspa/vincr.sx) and by the old one on the chip (✅ one board, 2026-12-22), in either text
order. The machine stops there (`Machine.vIncr`). Reported unless the increment does not change
or rV is set again before its next use. -/
def ruleVincr (c : Ctx) : RM Unit := do
  let mut incrV : Option Int := none
  for k in [0:c.size] do
    if (c.idx? k).isNone then
      incrV := none
      continue
    let some i := c.idx? k | continue
    let b := c.p.bundles[i]!
    let bi := c.info i
    let new? := (bi.incrSets.filter (·.1 == 3)).getLast?.map (·.2)
    if let some new := new? then
      let same := new.isSome && new == incrV
      if writesThroughRV b && !same && !(bi.ptrSets.any (·.1 == 3)) && rvUsedLater c k then
        report c i "T17-vincr-same" .error
          "set.VRAincr rV beside a write through rV (fill / mv.w [rV]): ISS and silicon differ, the ISS steps rV by the new increment, the chip by the old one; put the set into the next bundle for the old step, into an earlier one for the new step (measured 2026-12-22)"
    if b.insns.any (fun ins => lowerS ins.mnemonic == "clr.vra") then incrV := some 0
    if let some new := new? then incrV := new

/-! ### T19 — VRA address ranges across calls and range 2 alone -/

/-- What a trace knows about one range of one port: `some true` set (not `0, 0`), `some false`
inactive, `none` unknown. -/
abbrev RangeK := Option Bool

/-- The ports a bundle steps: `rd Sx`, `wr` (rV), `fill` / `mv.* [rV]` (rV), vector stores (rSt). -/
def portsStepped (b : Bundle) (bi : BInfo) : List Nat :=
  let v := if bi.wrAU || bi.wrSAU || bi.fillV || writesThroughRV b then [3] else []
  let st := if bi.vstore then [4] else []
  (bi.rdPorts ++ v ++ st).eraseDups

/-- `set.VRArange1/2 rX, a, b` of a bundle: (range, port, active?); an operand that is not a
constant counts as active. -/
def rangeSets (b : Bundle) : List (Nat × Nat × Bool) :=
  b.insns.filterMap fun ins =>
    let (stem, sfx) := splitMnemonic ins.mnemonic
    if stem != "set" then none else
    let n := match sfx with
      | ["vrarange1"] => some 1
      | ["vrarange2"] => some 2
      | _ => none
    match n, ins.operands with
    | some n, [p, a, b] =>
      (parsePtr p).map fun port =>
        (n, port, !(evalConst a == some 0 && evalConst b == some 0))
    | _, _ => none

/-- 🧪 corpus scan + ISS 2026-12-22 (tests/machine/vspa/vrange.sx): ranges are
left active on return by almost every function that sets one, and the callee clears (`clr.VRA`)
at entry; so at entry and after a `jsr` a port's ranges are unknown (T19-vra-unknown). A step
through a port with range 2 set and range 1 at `0, 0` traps the ISS (T19-vra-range2). -/
def ruleVra (c : Ctx) : RM Unit := do
  -- per port: range 1, range 2, and why they are unknown (`none`: do not report — code reached
  -- only by a jump, or already reported)
  let mut r1 : Array RangeK := Array.replicate 5 none
  let mut r2 : Array RangeK := Array.replicate 5 none
  let mut why : Array (Option String) :=
    Array.replicate 5 (if c.clean[0]?.getD false then some "at function entry" else none)
  for k in [0:c.size] do
    match c.els[k]! with
    | .barrier w =>
      r1 := Array.replicate 5 none
      r2 := Array.replicate 5 none
      let reason := if w.startsWith "subroutine call" then some ("after the " ++ w) else none
      why := Array.replicate 5 reason
    | .b i =>
      let b := c.p.bundles[i]!
      let bi := c.info i
      for q in portsStepped b bi do
        if r1[q]! == some false && r2[q]! == some true then
          report c i "T19-vra-range2" .error
            s!"a step through {portName q} with range 2 set and range 1 at 0, 0: the ISS traps (rc=1) at the first such access (ISS-measured 2026-12-22, tests/machine/vspa/vrange.sx); set range 1 too, or clear range 2"
        else if r1[q]!.isNone || r2[q]!.isNone then
          if let some w := why[q]! then
            report c i "T19-vra-unknown" .warning
              s!"a step through {portName q} while its address ranges are unknown ({w}): callers leave ranges active (89 of the 90 corpus functions that set one return with it); clr.VRA or set both ranges of {portName q} first (corpus scan 2026-12-22)"
            why := why.set! q none
      -- clr.VRA, then the range sets, take effect from the next bundle
      if b.insns.any (fun ins => lowerS ins.mnemonic == "clr.vra") then
        r1 := Array.replicate 5 (some false)
        r2 := Array.replicate 5 (some false)
      for (n, q, act) in rangeSets b do
        if n == 1 then r1 := r1.set! q (some act) else r2 := r2.set! q (some act)

/-! ### T11/T12/T13 — scalar-side setup times -/

def isStore (b : Bundle) : Bool :=
  b.insns.any fun ins => (splitMnemonic ins.mnemonic).1.startsWith "st"

def ruleScalar (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let bi := c.info i
    if bi.ccUse then
      match c.back k 1 with
      | .bundle j =>
        -- interleaved compares (cmp A; cmp B; op.cc on A; op.cc on B) are a common,
        -- deliberate idiom: only flag when no other compare sits 2–4 bundles back
        let older := c.backHas k 2 (·.ccSet) || c.backHas k 3 (·.ccSet) || c.backHas k 4 (·.ccSet)
        if (c.info j).ccSet && !older then
          report c i "T11-cc-setup" .warning
            s!"conditional instruction right after the compare at line {c.line j}: it still sees the condition codes from before that compare (CCs need one intervening bundle, ISA 03g §4.19.3, Table 74)"
      | _ => pure ()
    for r in bi.loads do
      if isRegTok r then
        for d in [1:4] do
          match c.fwd k d with
          | .bundle j =>
            if (c.info j).regReads.contains r then
              report c j "T12-lds-use" .warning
                s!"reads {r}{asTarget (c.info j) r} {d} bundle(s) after the scalar load at line {c.line i}; the loaded value is usable only 4 bundles after the ld (ISS-measured; ISA 03c: lands after 3 cycles)"
              break
          | _ => pure ()
    if bi.done then
      for d in [0:4] do
        match c.back k d with
        | .bundle j =>
          let bj := c.info j
          if bj.vload || bj.sload.isSome then
            report c i "T13-done-pending" .error
              s!"done {d} bundle(s) after the load at line {c.line j}; done must wait until the load completes (3 bundles; ISA 03c §4.8.3.1)"
            break
          if d ≤ 1 && isStore c.p.bundles[j]! then
            report c i "T13-done-pending" .error
              s!"done {d} bundle(s) after the store at line {c.line j}; done must not be in the bundle right after a store (ISA 03c §4.8.3.2)"
            break
        | _ => pure ()

/-- Does bundle `b` read a VRA element into `r` (`mv.w` / `mv.h r, [rS0]`)? -/
def vraReadInto (b : Bundle) (r : String) : Bool :=
  b.insns.any fun ins =>
    let (st, sf) := splitMnemonic ins.mnemonic
    isVraRead st sf ins.operands && lowerS (trimS (ins.operands.headD "")) == r

/-- T17/T18: oracle 🧪 ISS 2026-12-21 (BACKEND.md §5.3 for the reads; oracle WAW probe for the
writes): an `mpy` result is seen from the 4th bundle on, a `div`/`mod` result from the 7th, a `log2` result
from the 2nd; an earlier reader sees the old value. The target of `sub g3, 1` is such a reader; the
target of an op with a condition alone is not (`Targets.lean`). A late result (loads and `mpy` L = 4, `div`/`mod` L = 7)
lands after a younger write to the same register 1 … L−2 bundles later, and overwrites it. -/
def ruleLate (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    for (r, L) in (c.info i).late do
      if !isRegTok r then continue
      let isLd := (c.info i).loads.contains r
      let vraRd := L == 2 && vraReadInto c.p.bundles[i]! r
      -- a slow-range `mvip` read (Classify; MACHINE.md "IP registers"); a VRA element read has
      -- the same L = 2, its readers get their own rule name
      let log2 := L == 2 && c.p.bundles[i]!.insns.any fun ins => unslot (splitMnemonic ins.mnemonic).1 == "log2"
      let slowIp := L == 2 && !log2
      let what := if isLd then "ld" else if vraRd then "mv.w/mv.h [rS0]" else if slowIp then "slow-range mvip read" else if L == 4 then "mpy" else if log2 then "log2" else "div/mod"
      let mut d := 1
      -- `jsr gX` / `jmp gX` read gX one bundle earlier than other readers: walk one further
      while d ≤ L do
        match c.fwd k d with
        | .bundle j =>
          let bj := c.info j
          if bj.jumpReg == some r && L > 2 then
            report c j "T17-jump-reg" .error
              s!"{if bj.jump.any (·.kind == .jsr) then "jsr" else "jmp"} through {r} {d} bundle(s) after the {what} at line {c.line i}, which writes it: a jump reads its register one bundle early and sees the result only from the {L + 1}th bundle on (oracle probe, ISS-measured 2026-12-21)"
          else if d < L && vraRd && bj.regReads.contains r then
            report c j "T17-vra-read-use" .error
              s!"reads {r}{asTarget bj r} {d} bundle(s) after the {what} at line {c.line i}, which writes it: a VRA element reaches {r} from the 2nd bundle on, so this reader sees the old value (ISS-measured 2026-12-22, docs/RULES.md)"
          else if d < L && !isLd && slowIp && bj.regReads.contains r then
            report c j "T17-mvip-slow" .error
              s!"reads {r}{asTarget bj r} {d} bundle(s) after the {what} at line {c.line i}: a read of IP words 0x40..0xFF reaches {r} one bundle later than other reads, so this reader sees the old value (ISS-measured 2026-12-21 and silicon, MACHINE.md \"IP registers\")"
          else if d < L && !isLd && bj.regReads.contains r then
            report c j "T17-mpy-div-use" .error
              s!"reads {r}{asTarget bj r} {d} bundle(s) after the {what} at line {c.line i}, which writes it: the result is seen only from the {L}th bundle on, earlier readers see the old value (BACKEND.md §5.3, ISS)"
          -- a younger late write has its own latency: a `ld` after a `ld` lands after it
          let own := ((bj.late.find? (·.1 == r)).map (·.2)).getD 1
          if d + own < L && (bj.regWrites.contains r || bj.late.any (·.1 == r)) then
            report c j "T18-late-waw" .error
              s!"writes {r} {d} bundle(s) after the late write at line {c.line i} (result after {L} bundles): that result lands later and overwrites this one (oracle WAW probe, ISS-measured 2026-12-21)"
            d := L
          else if bj.regWrites.contains r || bj.late.any (·.1 == r) then
            d := L
          d := d + 1
        | _ => d := L + 1
  -- a plain write right before `jsr gX` / `jmp gX` through the same register
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let bi := c.info i
    for r in bi.regWrites do
      if bi.late.any (·.1 == r) then continue
      match c.fwd k 1 with
      | .bundle j =>
        if (c.info j).jumpReg == some r then
          report c j "T17-jump-reg" .error
            s!"jump through {r} in the bundle right after the write at line {c.line i}: a jump reads its register one bundle early and still sees the old value (oracle probe, ISS-measured 2026-12-21)"
      | _ => pure ()

/-! ### Static rules: T4 fnop, T6 pointer same bundle, T9 loops, T10 jumps -/

def staticRules (p : Prog) : Array Diag := Id.run do
  let mut ds : Array Diag := p.diags
  let n := p.bundles.size
  let d (i : Nat) (rule : String) (sev : Severity) (msg : String) : Diag :=
    ⟨p.file, p.line i, rule, sev, msg⟩
  for i in [0:n] do
    let bi := p.info[i]!
    if bi.fnop && bi.nonFnop > 0 then
      -- oracle 🧪 ISS 2026-12-20: `fnop; rts` / `rts; fnop` assemble and the rts is taken;
      -- `jmp L; fnop` and `mv g0, 3; fnop` do not assemble (opC / opS slot)
      let onlyJump := bi.jump.isSome && bi.nonFnop == 1
      if onlyJump && (bi.jump.map (·.kind == .rts)).getD false then
        pure ()
      else if onlyJump then
        ds := ds.push (d i "T4-fnop-bundle" .error
          s!"fnop beside jmp/jsr does not assemble (\"Invalid opC instruction at the position of 2\"); only rts may share a bundle with fnop ({oracleT})")
      else
        ds := ds.push (d i "T4-fnop-bundle" .error
          s!"fnop is a full null op: the other {bi.nonFnop} instruction(s) of this bundle are lost ({issNote})")
    for (ptr, _) in bi.ptrSets do
      if ptr < 3 && bi.rdPorts.contains ptr then
        ds := ds.push (d i "T6-vraptr-same-bundle" .info
          s!"rd S{ptr} in the bundle that sets {ptrName ptr} uses the old pointer (set.VRAptr acts from the next bundle; {issNote})")
      if ptr == 3 && bi.wrAU then
        ds := ds.push (d i "T6-vraptr-same-bundle" .info
          s!"wr in the bundle that sets rV writes through the old rV ({issNote})")
    -- label-form set.loop needs the markers
    if let some ops := bi.setLoop then
      if ops.length == 3 then
        let ls := ops[1]!
        let le := ops[2]!
        match p.labels.get? ls with
        | some b =>
          if p.info[b]!.loopBegin == 0 then
            ds := ds.push (d b "T9-loop-markers" .error
              s!"{ls} is the start label of the set.loop at line {p.line i} but its bundle has no loop_begin: the body runs once, without an error (ISS-measured)")
        | none =>
          ds := ds.push (d i "T9-loop-markers" .warning s!"set.loop start label {ls} not found")
        match p.labels.get? le with
        | some e =>
          if p.info[e]!.loopEnd == 0 then
            ds := ds.push (d e "T9-loop-markers" .error
              s!"{le} is the end label of the set.loop at line {p.line i} but its bundle has no loop_end: the body runs once, without an error (ISS-measured)")
        | none =>
          ds := ds.push (d i "T9-loop-markers" .warning s!"set.loop end label {le} not found")
    -- jumps: delay slots
    if let some jp := bi.jump then
      for dd in [1:3] do
        if i + dd < n then
          let bj := p.info[i + dd]!
          if bj.loopBegin > 0 then
            ds := ds.push (d (i + dd) "T10-jump-delay-slot" .error
              s!"loop_begin in a delay slot of the jump at line {p.line i} (ISA 03g §4.17.5 #1)")
          match bj.jump with
          | some jq =>
            if jq.kind == .rts then
              ds := ds.push (d (i + dd) "T10-jump-delay-slot" .error
                s!"rts in a delay slot of the jump at line {p.line i} (ISA 03g §4.18.1)")
            else if !(jp.conditional && jq.conditional) then
              ds := ds.push (d (i + dd) "T10-jump-back-to-back" .error
                s!"jump in a delay slot of the jump at line {p.line i}; only all-conditional back-to-back jumps are allowed (ISA 03g §4.18.3)")
          | none => pure ()
  -- a set.loop that no loop_begin consumes
  for s in [0:n] do
    if p.info[s]!.setLoop.isNone then continue
    let mut k := s
    let mut used := false
    while k < n do
      if p.info[k]!.loopBegin > 0 then used := true; break
      if k > s && p.info[k]!.setLoop.isSome then break
      if let some jp := p.info[k]!.jump then
        if jp.kind == .rts || (!jp.conditional && jp.kind == .jmp) then break
      k := k + 1
    if !used then
      ds := ds.push (d s "T9-setloop-unused" .warning
        "no loop_begin follows this set.loop before the next set.loop or the end of the routine: it is dead (harmless), or the loop it was meant for never starts and its body runs once (ISA 03g §4.17)")
  -- loops
  for (b, e) in p.loopEnd.toList do
    match p.setLoopFor b with
    | none =>
      ds := ds.push (d b "T9-loop-no-setloop" .error
        "loop_begin without a set.loop since the previous loop_begin (ISA 03g §4.17.5 #3)")
    | some (s, _) =>
      if s == b then
        ds := ds.push (d b "T9-loop-setloop-gap" .error
          "set.loop and loop_begin in one bundle (ISA 03g §4.17: loop_begin may not be paired with set.loop)")
      else if s + 1 == b then
        ds := ds.push (d b "T9-loop-setloop-gap" .error
          s!"loop_begin directly after the set.loop at line {p.line s}; at least one bundle must separate them (ISA 03g §4.17.5 #2)")
    for k in [Nat.max b (e - 2):e + 1] do
      if k ≥ b then
        let bk := p.info[k]!
        if let some jp := bk.jump then
          if jp.kind != .rts then
            ds := ds.push (d k "T9-loop-jump-tail" .error
              s!"jmp/jsr in the last 3 bundles of the loop ending at line {p.line e}: loop_end would sit in its delay slots (ISA 03g §4.17.5 #6)")
        if bk.loopStop then
          ds := ds.push (d k "T9-loop-stop-tail" .error
            s!"loop_stop in the last 3 bundles of the loop ending at line {p.line e} (ISA 03g §4.17.5 #11)")
    for (b2, e2) in p.loopEnd.toList do
      if b < b2 && e2 < e && e2 + 1 - b2 ≤ 2 && e - e2 ≤ 2 then
        -- the manual's illegal examples have the inner loop end 1 bundle before the
        -- outer one; NXP's own decimator/dft kernels use a distance of 2
        let sev := if e - e2 == 1 then Severity.error else .warning
        ds := ds.push (d e2 "T9-loop-short-inner-tail" sev
          s!"a {e2 + 1 - b2}-bundle loop ends {e - e2} bundle(s) before the end of the outer loop (line {p.line e}): the outer loop_end sits in the inner loop_end's delay slots, \"non-deterministic\" per ISA 03g §4.17.5 #7")
  return ds

/-! ### T14 — NCO phase write -/

def ncoProbe : String :=
  "ISS-measured by the oracle workstream 2026-12-21, oracle/probe_nco.py"

/-- `mv nco_phase, gX`: writes the NCO phase (and swaps the accumulator into gX). -/
def hasPhaseWrite (b : Bundle) : Bool :=
  b.insns.any fun ins =>
    let (stem, sfx) := splitMnemonic ins.mnemonic
    stem == "mv" && sfx.isEmpty && lowerS (trimS (ins.operands.headD "")) == "nco_phase"

/-- A `rd S1`: under `set.Smode … S1nco` it draws NCO samples like an `nco` (MACHINE.md §NCO). -/
def hasRdS1 (b : Bundle) : Bool :=
  b.insns.any fun ins =>
    (splitMnemonic ins.mnemonic).1 == "rd" && ins.operands.length == 1 &&
      lowerS (trimS (ins.operands.headD "")) == "s1"

/-- The S1 mode a `set.Smode` in `b` sets, if it sets one (lower case, e.g. `s1nco`). -/
def smodeS1 (b : Bundle) : Option String :=
  b.insns.findSome? fun ins =>
    if lowerS ins.mnemonic != "set.smode" then none
    else (ins.operands.map (lowerS ∘ trimS)).find? (·.startsWith "s1")

/-- Is S1 under `S1nco` at trace position `k`? The newest `set.Smode` that names an S1 mode, on
the unrolled trace before `k` (and in its segment), says; none found counts as no. -/
def s1NcoAt (c : Ctx) (k : Nat) : Bool := Id.run do
  for d in [1:k + 1] do
    match c.back k d with
    | .bundle j => if let some m := smodeS1 c.p.bundles[j]! then return m == "s1nco"
    | _ => return false
  return false

/-- T14: oracle 🧪 ISS 2026-12-21 (oracle/probe_nco.py): a phase write reaches the NCO 2
bundles later. An `nco` in the write's own bundle or the next one still continues the old
accumulator, and the first `nco` ≥ 2 bundles after the write starts at the new phase (the
advances of the earlier ones are dropped). -/
def ruleNco (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let b := c.p.bundles[i]!
    let what := if hasNco b then some "nco" else if hasRdS1 b && s1NcoAt c k then some "rd S1" else none
    let some w := what | continue
    for d in [0, 1] do
      if let .bundle j := c.back k d then
        if hasPhaseWrite c.p.bundles[j]! then
          report c i "T14-nco-phase-early" .warning
            s!"this {w} is {d} bundle(s) after `mv nco_phase` (line {c.line j}): it still continues the old accumulator; the new phase applies from the first NCO draw 2 or more bundles after the write ({ncoProbe})"

/-- The source register of `mv nco_phase, gX` in `b`, if any (lower case). -/
def phaseSwapReg (b : Bundle) : Option String :=
  b.insns.findSome? fun ins =>
    let (stem, sfx) := splitMnemonic ins.mnemonic
    match ins.operands with
    | [d, x] =>
      let x := lowerS (trimS x)
      if stem == "mv" && sfx.isEmpty && lowerS (trimS d) == "nco_phase" && x.startsWith "g" then some x
      else none
    | _ => none

/-- T14-nco-swap: `mv nco_phase, gX` is an exchange. gX holds the old phase look-ahead (the
accumulator plus v) from the next bundle on (🧪 ISS 2026-12-21, `oracle/probe_nco.py` cases
`swap_val`, `swap_lat1`, and ✅ one board in check 3; scratch probe: reads at 1–4 bundles all see
it). A read of gX after the write and before gX is written again uses that value, not the phase
written. NXP code does that on purpose (phase continuation); compiled code that treats gX as
unchanged is wrong. -/
def ruleNcoSwap (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let some r := phaseSwapReg c.p.bundles[i]! | continue
    let mut d := 1
    while d ≤ 64 do
      match c.fwd k d with
      | .bundle j =>
        let b := c.info j
        if b.regReads.contains r then
          report c j "T14-nco-swap" .warning
            s!"reads {r}{asTarget b r} {d} bundle(s) after `mv nco_phase, {r}` (line {c.line i}): that write is an exchange, {r} now holds the old phase look-ahead (accumulator + v), not the phase written; copy the phase to another register first if it is still needed ({ncoProbe})"
          d := 65
        else if b.regWrites.contains r || (b.late.any (·.1 == r)) then d := 65
        else d := d + 1
      | _ => d := 65

/-! ### T17-xtrm-use — the extrema engine's result latency -/

/-- The operands of a `set.xtrm` in bundle `b`, lower case. -/
def xtrmCfg? (b : Bundle) : Option (List String) :=
  b.insns.findSome? fun ins =>
    if lowerS ins.mnemonic == "set.xtrm" then some (ins.operands.map (lowerS ∘ trimS)) else none

/-- S2prec of a `set.prec` in bundle `b` (its third operand), lower case. -/
def s2Prec? (b : Bundle) : Option String :=
  b.insns.findSome? fun ins =>
    if lowerS ins.mnemonic == "set.prec" then (ins.operands.map (lowerS ∘ trimS))[2]? else none

/-- The result registers of an `xtrm` in bundle `b`. -/
def xtrmDests (b : Bundle) : List String :=
  b.insns.flatMap fun ins =>
    if (splitMnemonic ins.mnemonic).1 == "xtrm" then
      (ins.operands.map (lowerS ∘ trimS)).filter isRegTok
    else []

/-- The bundle from which an `xtrm`'s result is seen (🧪 ISS 2026-12-22, scratch probe, N = 4 …
512 half-words; half and single S2prec; `all`, and `even` under half — the ISS does not support
`even` under single): N half-words, M elements searched (N under half, N/2 under single; halved
again in `even` mode), B = 32 elements (half) or 16 (single). In `all` mode this is the ISA
formula 2 + ⌈M/B⌉ + log2 min(M, B); in `even` mode the engine still steps through all N
half-words, one group of 32 per bundle, so for N ≥ 128 the result comes later than the ISA
formula says. -/
def xtrmLat (n : Nat) (even single : Bool) : Nat :=
  let el := if single then n / 2 else n
  let m := if even then el / 2 else el
  let bb := if single then 16 else 32
  Nat.log2 (min m bb) + max (2 + (m + bb - 1) / bb) (1 + (n + 31) / 32)

#guard [xtrmLat 4 false false, xtrmLat 32 false false, xtrmLat 128 false false,
        xtrmLat 512 false false] == [5, 8, 11, 23]
#guard [xtrmLat 4 true false, xtrmLat 32 true false, xtrmLat 128 true false,
        xtrmLat 512 true false] == [4, 7, 10, 22]
#guard [xtrmLat 4 false true, xtrmLat 32 false true, xtrmLat 128 false true,
        xtrmLat 512 false true] == [4, 7, 10, 22]

/-- T17-xtrm-use: a reader of an `xtrm` result before its latency sees the old value. The
configuration is the newest `set.xtrm` and `set.prec` before the `xtrm` on the trace (in its
segment); without both the `xtrm` is not checked. -/
def ruleXtrm (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let ds := xtrmDests c.p.bundles[i]!
    if ds.isEmpty then continue
    let mut cfg : Option (List String) := none
    let mut prec : Option String := none
    let mut d := 1
    while d ≤ k && (cfg.isNone || prec.isNone) do
      match c.back k d with
      | .bundle j =>
        let b := c.p.bundles[j]!
        if cfg.isNone then cfg := xtrmCfg? b
        if prec.isNone then prec := s2Prec? b
        d := d + 1
      | _ => d := k + 1
    let (some ops, some p) := (cfg, prec) | continue
    let some nv := (ops[4]?).bind (fun x => evalConst x) | continue
    if nv ≤ 0 then continue
    let L := xtrmLat nv.toNat (ops[2]? == some "even") (p == "single")
    for r in ds do
      let mut e := 1
      while e < L do
        match c.fwd k e with
        | .bundle j =>
          let b := c.info j
          if b.regReads.contains r then
            report c j "T17-xtrm-use" .error
              s!"reads {r}{asTarget b r} {e} bundle(s) after the xtrm at line {c.line i}: with N = {nv}, {ops.getD 2 "?"} mode and S2prec {p} its result is seen only from the {L}th bundle on, earlier readers see the old value (ISS-measured 2026-12-22, docs/RULES.md)"
            e := L
          else if b.regWrites.contains r || b.late.any (·.1 == r) then
            let own := ((b.late.find? (·.1 == r)).map (·.2)).getD 1
            if e + own < L then
              report c j "T18-late-waw" .error
                s!"writes {r} {e} bundle(s) after the xtrm at line {c.line i} (result after {L} bundles): that result lands later and overwrites this one (ISS-measured 2026-12-23, tests/timing/target)"
            e := L
          else e := e + 1
        | _ => e := L

/-- `set.nco`, `mv nco_k, …`, `add nco_k, …`, `mv nco_freq, gX`: generator set-up. -/
def hasNcoSetup (b : Bundle) : Bool :=
  b.insns.any fun ins =>
    let m := lowerS ins.mnemonic
    let d := lowerS (trimS (ins.operands.headD ""))
    m == "set.nco" || ((m == "mv" || m == "add") && ins.operands.length == 2 &&
      (d == "nco_k" || (m == "mv" && d == "nco_freq")))

/-- T14: oracle 🧪 ISS 2026-12-21 (oracle/probe_nco.py, cases `setnco_d*`, `k_d*`, `kimm_d*`,
`freq_d*`): `set.nco`, both `nco_k` forms and `mv nco_freq` reach the generator 3 bundles
later; an `nco` 0–2 bundles after one still runs with the old mode, k and f. -/
def ruleNcoSetup (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    if !hasNco c.p.bundles[i]! then continue
    for d in [0, 1, 2] do
      if let .bundle j := c.back k d then
        if hasNcoSetup c.p.bundles[j]! then
          report c i "T14-nco-setup-early" .info
            s!"this nco is {d} bundle(s) after the NCO set-up at line {c.line j}: it still runs with the old mode, k and f; set.nco, nco_k and nco_freq reach the generator 3 bundles later ({ncoProbe})"

/-- The immediate `nco_k` forms: `mv nco_k, n`, `add nco_k, n` (not `mv nco_k, gX`). -/
def hasNcoKImm (b : Bundle) : Bool :=
  b.insns.any fun ins =>
    let m := lowerS ins.mnemonic
    match ins.operands with
    | [d, x] =>
      let x := lowerS (trimS x)
      let isReg := x.startsWith "g" && x.length > 1 && (x.drop 1).all Char.isDigit
      (m == "mv" || m == "add") && lowerS (trimS d) == "nco_k" && !isReg
    | _ => false

def hasFreqWrite (b : Bundle) : Bool :=
  b.insns.any fun ins =>
    lowerS ins.mnemonic == "mv" && ins.operands.length == 2 &&
      lowerS (trimS (ins.operands.headD "")) == "nco_freq"

def hasSetNco (b : Bundle) : Bool :=
  b.insns.any fun ins => lowerS ins.mnemonic == "set.nco"

/-- T15: the immediate `nco_k` forms after a `mv nco_freq` (since the last `set.nco`). ISS and
silicon differ here: the ISS puts f back to the f of the last `set.nco`, silicon keeps the
written f (✅ one board, 2026-12-21; MACHINE.md §NCO). The model follows silicon. An `nco` ≥ 3
bundles after such a form, with no `mv nco_freq` / `set.nco` in between, runs differently on the
two. Hand code that re-writes `nco_freq` after `add nco_k` is not flagged. -/
def ruleNcoKImm (c : Ctx) : RM Unit := do
  -- fw: an f written since the last set.nco; imm: line of an immediate form after it (pending)
  let mut fw := false
  let mut imm : Option (Nat × Nat) := none   -- (position, bundle index)
  let mut seg := 0
  for k in [0:c.size] do
    if c.segStart[k]! != seg then
      seg := c.segStart[k]!; fw := false; imm := none
    let some i := c.idx? k | continue
    let b := c.p.bundles[i]!
    if hasNco b then
      if let some (q, j) := imm then
        if k ≥ q + 3 then
          report c i "T15-nco-kimm-f" .warning
            s!"ISS and silicon differ here; model follows silicon: after the immediate nco_k form at line {c.line j}, silicon runs this nco with the f of the mv nco_freq, the ISS with the f of the last set.nco; write nco_freq again after the nco_k form to make both agree (silicon: one board 2026-12-21, oracle/probe_nco.py check 8)"
    if hasSetNco b then fw := false; imm := none
    if hasNcoKImm b && fw then imm := some (k, i)
    if hasFreqWrite b then fw := true; imm := none

/-- The Vprec operand (the 5th) of a `set.prec` in this bundle, lower case. -/
def setPrecV? (b : Bundle) : Option String :=
  (b.insns.find? fun ins => lowerS ins.mnemonic == "set.prec" && ins.operands.length == 5).map
    fun ins => lowerS (trimS ins.operands[4]!)

def hasWrFn (b : Bundle) : Bool :=
  b.insns.any fun ins => lowerS ins.mnemonic == "wr.fn"

/-- T16: oracle 🧪 ISS 2026-12-21 (set.prec probes): `wr.fn` converts its samples under Vprec
half / half_fixed, and it uses the Vprec of a `set.prec` 7 or more bundles earlier. A `wr.fn`
0–6 bundles after a `set.prec` that changes Vprec still writes in the old format. Only a known
change is flagged (the Vprec before the `set.prec` is known in the same segment). -/
def ruleWrFnPrec (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    if !hasWrFn c.p.bundles[i]! then continue
    for d in [0:7] do
      if let .bundle j := c.back k d then
        if let some vNew := setPrecV? c.p.bundles[j]! then
          -- the Vprec before it: the previous set.prec in this segment, or single at a clean start
          let mut vOld : Option String := none
          let mut e := d + 1
          let mut go := true
          while go do
            match c.back k e with
            | .bundle j2 =>
              if let some v := setPrecV? c.p.bundles[j2]! then vOld := some v; go := false
            | .empty => vOld := some "single"; go := false
            | .unknown => go := false
            e := e + 1
          if let some vo := vOld then
            if vo != vNew then
              report c i "T16-wrfn-prec-early" .warning
                s!"this wr.fn is {d} bundle(s) after the set.prec at line {c.line j}, which changes Vprec from {vo} to {vNew}: it still writes in {vo} format; wr.fn uses the Vprec of a set.prec 7 or more bundles earlier (oracle set.prec probes, ISS-measured 2026-12-21)"
          break

/-! ### Rules found by the random packer test (tests/pack/rand_pack.py, 🧪 ISS 2026-12-22; silicon not
checked) -/

/-- T5-wr-prec: a `wr` writes in the format of the newest `set.prec` ≥ 7 bundles before it, wherever
the rd of its op was. The two agree when the wr comes 6 bundles after the rd; a later wr takes a
`set.prec` in between. Flagged when that `set.prec` changes a known Vprec. -/
def ruleWrPrec (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    if !(c.info i).wrAU then continue
    -- the op it writes (`clr.au` gives 0 in every format), and that op's newest rd
    let mut d := 4
    let mut op : Option Nat := none
    let mut go := true
    while go do
      match c.back k d with
      | .bundle j =>
        if (c.info j).clrAu then go := false
        else if (c.info j).auOp then op := some d; go := false
      | _ => go := false
      d := d + 1
    let some dop := op | continue
    d := dop + 2
    go := true
    let mut rdAt : Option Nat := none
    while go do
      match c.back k d with
      | .bundle j => if !(c.info j).rdPorts.isEmpty then rdAt := some d; go := false
      | _ => go := false
      d := d + 1
    let some drd := rdAt | continue
    -- the set.prec the wr uses, if it is not before the rd
    let mut used : Option (Nat × String) := none
    for e in [7:drd + 1] do
      if used.isNone then
        if let .bundle j := c.back k e then
          if let some v := setPrecV? c.p.bundles[j]! then used := some (j, v)
    let some (j, vNew) := used | continue
    let mut vOld : Option String := none
    d := drd + 1
    go := true
    while go do
      match c.back k d with
      | .bundle j2 => if let some v := setPrecV? c.p.bundles[j2]! then vOld := some v; go := false
      | .empty => vOld := some "single"; go := false
      | .unknown => go := false
      d := d + 1
    if let some vo := vOld then
      if vo != vNew then
        report c i "T5-wr-prec" .warning
          s!"this wr comes {drd} bundles after the rd of its op and writes in {vNew} format: it takes the Vprec of the set.prec at line {c.line j}, not the {vo} from before the rd; a wr uses the newest set.prec 7 or more bundles before the wr (ISS-measured 2026-12-22)"

/-- T16-nco-s1: on the ISS, from 2 bundles after an `nco` its samples are the S1 operand of every AU op,
until the next `rd S1` lands; on the chip S1 stays as it was (✅ one board, 2026-12-23, 2 to 12
bundles after the `nco`). Flagged on an AU op without `.sau`. -/
def ruleNcoS1 (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let au := c.p.bundles[i]!.insns.any fun ins =>
      (classify { c.p.bundles[i]! with insns := [ins] }).auOp && !(lowerS ins.mnemonic).endsWith ".sau"
    if !au then continue
    let mut d := 2
    let mut go := true
    while go do
      match c.back k d with
      | .bundle j =>
        if (c.info j).rdPorts.contains 1 then go := false
        else if hasNco c.p.bundles[j]! then
          go := false
          report c i "T16-nco-s1" .warning
            s!"ISS and silicon differ: on the ISS this AU op takes the samples of the nco at line {c.line j} as its S1 operand (as with .sau), on the chip the last rd S1 (measured 2 to 12 bundles after the nco): rd S1 again after the nco, or write .sau if the samples are meant (measured 2026-12-23)"
      | _ => go := false
      d := d + 1

/-- Bundles in which the ISS loses an op although vspa2-as takes them (T17-mv-lost, T17-sth-au,
T17-ldhs-mads), and
the lost rV step 3 bundles after a scalar load (T17-ld-rvstep). ISS and silicon differ: none of it
happens on the chip in the forms of quirk.sx (✅ one board, 2026-12-22); `ldh.s` beside `mads` was not
measured there. -/
def ruleLostOp (c : Ctx) : RM Unit := do
  for k in [0:c.size] do
    let some i := c.idx? k | continue
    let b := c.p.bundles[i]!
    let bi := c.info i
    let isReg (o : String) : Bool :=
      let cs := (lowerS (trimS o)).toList
      (cs.head? == some 'g' || cs.head? == some 'a') && cs.length > 1 && (cs.drop 1).all Char.isDigit
    let wide := (bi.ptrSets ++ bi.incrSets).any fun (_, v) => match v with
      | some v => 256 ≤ v && v < 384
      | none => false
    if wide then
      for ins in b.insns do
        let (stem, sfx) := splitMnemonic ins.mnemonic
        let src := lowerS (trimS (ins.operands.getD 1 ""))
        if stem == "mv" && sfx.isEmpty && ins.operands.length == 2 && isReg (ins.operands.headD "") &&
            ["g6", "g7", "a10", "a11"].contains src then
          report c i "T17-mv-lost" .error
            s!"mv from {src} beside set.VRAptr / set.VRAincr with a value 256..383: ISS and silicon differ, on the ISS the mv is lost and its target keeps the old value; put them into two bundles (measured 2026-12-22)"
    let stems := b.insns.map fun ins => (splitMnemonic ins.mnemonic).1
    if stems.contains "sth" && ["rmad", "rmac", "mads", "maf"].any stems.contains then
      report c i "T17-sth-au" .error
        "sth beside rmad / rmac / mads / maf: ISS and silicon differ, on the ISS the AU op gives a wrong result (mostly 0); put them into two bundles (measured 2026-12-22)"
    if b.insns.any (fun ins => splitMnemonic ins.mnemonic == ("ldh", ["s"])) && stems.contains "mads" then
      report c i "T17-ldhs-mads" .error
        "ldh.s beside mads: on the ISS the AU op gives a wrong result (silicon not measured); put them into two bundles (measured 2026-12-23)"
    let clrRow := b.insns.any fun ins => (splitMnemonic ins.mnemonic).1 == "clr" &&
      (lowerS (trimS (ins.operands.headD ""))).startsWith "r"
    if writesThroughRV b && (clrRow || !bi.commits.isEmpty) && !(bi.ptrSets.any (·.1 == 3)) &&
        c.backHas k 3 (·.sload.isSome) && rvUsedLater c k then
      report c i "T17-ld-rvstep" .error
        "fill / mv [rV] beside ld.<mode> or clr Rn exactly 3 bundles after a scalar load: ISS and silicon differ, on the ISS rV's post-increment is lost; move one of them by a bundle (measured 2026-12-22)"

/-! ### Driver -/

def checkTraces (p : Prog) (traces : Array Trace) : Array Diag := Id.run do
  let mut out : Array Diag := #[]
  for t in traces do
    let c := mkCtx p t
    let act : RM Unit := do
      ruleT1 c; ruleT2 c; ruleT3 c; ruleT5 c; rulePtr c; ruleScalar c; ruleNco c; ruleNcoSwap c; ruleNcoSetup c; ruleNcoKImm c; ruleWrFnPrec c; ruleLate c; ruleXtrm c; ruleVptr c; ruleVptrTwice c; ruleVincrTwice c; ruleVincr c; ruleVra c; ruleWrPrec c; ruleNcoS1 c; ruleLostOp c
    let ((), o) := act.run {}
    out := out ++ o.diags
  return out

def sevRank : Severity → Nat
  | .error => 0 | .warning => 1 | .info => 2

/-- Keep the first diagnostic per (line, rule); sort by line. -/
def dedupe (ds : Array Diag) : Array Diag := Id.run do
  let mut seen : Std.HashMap (Nat × String) Unit := {}
  let mut out : Array Diag := #[]
  for x in ds do
    if seen.contains (x.line, x.rule) then continue
    seen := seen.insert (x.line, x.rule) ()
    out := out.push x
  return out.qsort fun a b => a.line < b.line || (a.line == b.line && a.rule < b.rule)

end Vspa.Timing
