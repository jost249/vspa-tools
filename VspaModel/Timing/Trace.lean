/-
Control structure of a parsed `.sx` program and the linear *traces* the timing
rules run on.

A trace is one execution path in bundle order (one element per issued bundle):
* it starts at an entry point (`.global` / `@function` symbol: clean pipeline) or,
  for code not reached otherwise, at the first unreached bundle with an *unknown*
  pipeline state (a leading barrier);
* hardware loops (`loop_begin` … `loop_end`) are unrolled: the body is emitted
  `k` times back to back (zero-overhead wrap), so the last bundles of one
  iteration feed the first bundles of the next — `k` is the literal iteration
  count if `set.loop` gives one, otherwise enough iterations that every look-back of 8 bundles
  inside the body stays inside the loop (at least 2). A count that is not known can also be
  smaller, down to 1 (0 runs the body 65536 times, docs/MACHINE.md): `shortTraces` adds those ways;
* `jmp`/`rts` (unconditional) end the trace after their two delay slots;
  conditional jumps fall through (`takenTraces` adds the taken edges); a `jsr` inserts a barrier
  after its delay slots
  (the callee's pipeline effects are unknown); `done` ends the trace.
Rules never look across a barrier: what lies behind one is "unknown", which
suppresses a finding instead of producing a false one.
-/
import VspaModel.Basic
import VspaModel.Sx.Expr
import VspaModel.Timing.Classify
import Std.Data.HashMap

namespace Vspa.Timing
open Vspa.Sx

structure Prog where
  file     : String
  bundles  : Array Bundle
  info     : Array BInfo
  labels   : Std.HashMap String Nat
  /-- `loop_begin` bundle → matching `loop_end` bundle. -/
  loopEnd  : Std.HashMap Nat Nat
  /-- Loop structure problems found while matching markers. -/
  diags    : Array Diag
  entries  : List String

def Prog.line (p : Prog) (i : Nat) : Nat := (p.bundles[i]?.map (·.line)).getD 0

/-- Nearest `set.loop` at or before bundle `b` (textually). -/
def setLoopForI (info : Array BInfo) (b : Nat) : Option (Nat × List String) := Id.run do
  let mut i := b + 1
  while i > 0 do
    i := i - 1
    if let some ops := info[i]!.setLoop then return some (i, ops)
    -- stop at an earlier loop_begin: its set.loop is not ours
    if i < b && info[i]!.loopBegin > 0 then return none
  return none

/-- Loop size (bundles) a `set.loop` gives for the loop starting at `b`:
label form `set.loop c, LS, LE`, numeric form `set.loop c, size`, or the count-only
form `set.loop c`, which keeps the size of the previous `set.loop` (ISA 03g §4.17.2). -/
def loopSize (info : Array BInfo) (labels : Std.HashMap String Nat) (b : Nat) : Option Nat :=
  match setLoopForI info b with
  | some (s, ops) =>
    let sized (o : List String) : Option Nat :=
      match o with
      | [_, sz] =>
        match evalConst sz with
        | some n => if n ≥ 1 then some n.toNat else none
        | none => none
      | _ => none
    match ops with
    | [_, ls, le] =>
      match labels.get? ls, labels.get? le with
      | some lb, some lend => if lb == b && lend ≥ b then some (lend + 1 - b) else none
      | _, _ => none
    | [_, _] => sized ops
    | [_] => Id.run do
      -- inherited size: previous set.loop (textually) with an explicit size
      let mut i := s
      while i > 0 do
        i := i - 1
        if let some o := info[i]!.setLoop then
          if o.length == 2 then return sized o
          if o.length == 3 then return none
      return none
    | _ => none
  | none => none

def buildProg (sp : SxProgram) (entries : List String) : Prog := Id.run do
  let info := sp.bundles.map classify
  let n := info.size
  let mut labels : Std.HashMap String Nat := {}
  for h : i in [0:sp.bundles.size] do
    for l in sp.bundles[i].labels do
      labels := labels.insert l i
  let mut diags : Array Diag := #[]
  let ln (i : Nat) : Nat := (sp.bundles[i]?.map (·.line)).getD 0
  -- marker matching (all loops), to compare with explicit sizes
  let mut stack : List Nat := []
  let mut marker : Std.HashMap Nat Nat := {}
  let mut strayEnds : List Nat := []
  for i in [0:n] do
    let bi := info[i]!
    for _ in [0:bi.loopBegin] do stack := i :: stack
    if bi.loopEnd ≥ 2 then
      diags := diags.push ⟨sp.file, ln i, "T9-loop-same-end", .error,
        "two hardware loops end in the same bundle (ISA 03g §4.17.5 #4: illegal)"⟩
    for _ in [0:bi.loopEnd] do
      match stack with
      | b :: rest => marker := marker.insert b i; stack := rest
      | [] => strayEnds := i :: strayEnds
  -- the hardware uses the size from set.loop when there is one
  let mut loopEnd : Std.HashMap Nat Nat := {}
  for b in [0:n] do
    if info[b]!.loopBegin == 0 then continue
    match loopSize info labels b, marker.get? b with
    | some sz, mk =>
      let e := b + sz - 1
      if e ≥ n then
        diags := diags.push ⟨sp.file, ln b, "T9-loop-size", .error,
          s!"set.loop gives a loop size of {sz} bundles, which runs past the end of the code"⟩
      else
        loopEnd := loopEnd.insert b e
        if info[e]!.loopEnd == 0 then
          match mk with
          | some m =>
            diags := diags.push ⟨sp.file, ln b, "T9-loop-size", .warning,
              s!"set.loop gives a loop size of {sz} bundles, so the hardware loop ends at line {ln e}; the loop_end marker at line {ln m} is ignored (ISA 03g §4.17.7: the size counts bundles from loop_begin to loop_end inclusive)"⟩
          | none =>
            diags := diags.push ⟨sp.file, ln b, "T9-loop-no-end-marker", .info,
              s!"loop of {sz} bundles (set.loop size) ends at line {ln e}, which has no loop_end marker"⟩
    | none, some m => loopEnd := loopEnd.insert b m
    | none, none =>
      diags := diags.push ⟨sp.file, ln b, "T9-loop-unmatched", .error,
        "loop_begin without a loop size (set.loop) and without a matching loop_end (ISA 03g §4.17.5 #10)"⟩
  for i in strayEnds do
    let covered := loopEnd.fold (fun acc _ e => acc || e == i) false
    if !covered then
      diags := diags.push ⟨sp.file, ln i, "T9-loop-unmatched", .warning,
        "loop_end without a matching loop_begin"⟩
  return { file := sp.file, bundles := sp.bundles, info, labels, loopEnd, diags, entries }

def Prog.setLoopFor (p : Prog) (b : Nat) : Option (Nat × List String) := setLoopForI p.info b

/-- Iteration count of the loop beginning at `b`, if `set.loop` gives a constant. -/
def Prog.literalCount (p : Prog) (b : Nat) : Option Nat :=
  match p.setLoopFor b with
  | some (_, c :: _) =>
    match (Vspa.Sx.parseIntLit (trimC c.toList)) with
    | some n => if n ≥ 1 then some n.toNat else none
    | none =>
      match evalConst c with
      | some n => if n ≥ 1 then some n.toNat else none
      | none => none
  | _ => none

inductive El where
  | b (idx : Nat)
  | barrier (why : String)
  deriving Inhabited

def El.idx? : El → Option Nat
  | .b i => some i
  | .barrier _ => none

/-- The iterations of one loop with an unknown count, as a trace shows them: where each starts, and
the position after the last. -/
structure LoopRun where
  its : List Nat
  stop : Nat
  deriving Inhabited

structure Trace where
  els : Array El
  /-- Bundle index where the trace starts (for messages). -/
  start : Nat
  /-- Loops with an unknown count, each at the count `unrollCount`. -/
  runs : Array LoopRun := #[]
  /-- A part of a longer way (`shortTraces`): the way goes on before the first element, and after
  the last. What stands near such an end is in another trace, with its surroundings. -/
  openL : Bool := false
  openR : Bool := false
  deriving Inhabited

structure WS where
  out     : Array El := #[]
  runs    : Array LoopRun := #[]
  covered : Array Bool
  halted  : Bool := false
  capHit  : Bool := false

def traceCap : Nat := 200000

def unrollCount (p : Prog) (b e : Nat) : Nat :=
  let len := e + 1 - b
  let need := Nat.max 2 (8 / len + 1)
  match p.literalCount b with
  | some n => Nat.min n need
  | none => need

partial def walkRange (p : Prog) (i0 j : Nat) (skipFirst : Bool) : StateM WS Bool := do
  let n := p.bundles.size
  let mut i := i0
  let mut skip := skipFirst
  while i ≤ j && i < n do
    if (← get).halted then return false
    if (← get).out.size > traceCap then
      modify fun s => { s with halted := true, capHit := true }
      return false
    let loopHere := if skip then none else p.loopEnd.get? i
    match loopHere with
    | some e =>
      if e ≤ j then
        let k := unrollCount p i e
        let mut its : Array Nat := #[]
        for _ in [0:k] do
          its := its.push (← get).out.size
          let ok ← walkRange p i e true
          if !ok then return false
        if (p.literalCount i).isNone then
          modify fun s => { s with runs := s.runs.push ⟨its.toList, s.out.size⟩ }
        i := e + 1
        skip := false
        continue
    | none => pure ()
    let emit (k : Nat) : StateM WS Unit :=
      modify fun s => { s with out := s.out.push (.b k), covered := s.covered.set! k true }
    emit i
    let bi := p.info[i]!
    if bi.done then
      modify fun s => { s with halted := true }
      return false
    match bi.jump with
    | some jp =>
      let uncond := !jp.conditional && jp.kind != .jsr
      if uncond then
        -- two delay slots, then the path leaves
        if i + 1 < n then emit (i + 1)
        if i + 2 < n then emit (i + 2)
        modify fun s => { s with halted := true }
        return false
      if jp.kind == .jsr then
        if i + 1 < n then emit (i + 1)
        if i + 2 < n then emit (i + 2)
        modify fun s => { s with out := s.out.push (.barrier s!"subroutine call at line {p.line i}") }
        i := i + 3
        skip := false
        continue
    | none => pure ()
    i := i + 1
    skip := false
  return true

/-- All traces of a program: one per entry point, then one per maximal stretch of
code that no trace reached (with an unknown start state). -/
def buildTraces (p : Prog) : Array Trace × Bool := Id.run do
  let n := p.bundles.size
  let mut covered : Array Bool := Array.replicate n false
  let mut traces : Array Trace := #[]
  let mut cap := false
  -- clean entries
  let mut starts : List Nat := []
  for e in p.entries do
    if let some i := p.labels.get? e then
      if !starts.contains i then starts := starts ++ [i]
  if starts.isEmpty && n > 0 then starts := [0]
  for s in starts do
    let (_, st) := (walkRange p s (n - 1) false).run { covered }
    covered := st.covered
    cap := cap || st.capHit
    traces := traces.push { els := st.out, start := s, runs := st.runs }
  -- unreached code: unknown state
  let mut i := 0
  while i < n do
    if covered[i]! then i := i + 1; continue
    let (_, st) := (walkRange p i (n - 1) false).run
      { covered, out := #[.barrier "code not reached from an entry point"] }
    covered := st.covered
    cap := cap || st.capHit
    traces := traces.push { els := st.out, start := i, runs := st.runs }
    i := i + 1
  return (traces, cap)

/-- Bundles a taken edge shows on either side of the jump: more than the longest latency (`div`,
`set.prec` → `wr`: 7), counted from either end. -/
def edgeWindow : Nat := 16

/-- The most bundles in a row without a jump or a loop marker: no block of the packer is longer. -/
def longestStretch (info : List BInfo) : Nat := Id.run do
  let mut best := 0
  let mut cur := 0
  for bi in info do
    cur := if bi.jump.isSome || bi.loopBegin > 0 || bi.loopEnd > 0 then 0 else cur + 1
    best := max best cur
  return best

/-- A way with some loops cut short: its trace, the loop runs still to decide, and the first and the last
position of the runs cut so far. -/
structure ShortWay where
  els : Array El
  runs : List LoopRun
  cuts : Option (Nat × Nat) := none

/-- Only the first `k` iterations of run `r`; `later` are the runs that end after it. `none`: an earlier cut is in
an iteration that this one drops, so the same way is found without it; or the way over the cut runs is
too long for one latency (8 bundles, besides one block, which the packer may shorten). -/
def ShortWay.cut (p : Prog) (w : ShortWay) (r : LoopRun) (k : Nat) (later : List LoopRun) : Option ShortWay :=
  let a := r.its.getD k r.stop
  let move (q : Nat) : Nat := if q ≥ r.stop then q - (r.stop - a) else q
  let s := (w.cuts.map (·.1)).getD (r.its.headD 0) |> min (r.its.headD 0)
  let els := w.els.extract 0 a ++ w.els.extract r.stop w.els.size
  let over := (els.extract s a).toList.filterMap fun e => e.idx?.bind (p.info[·]?)
  if (w.cuts.map (·.2)).getD 0 > a || over.length > 8 + longestStretch over then none
  else some { els, runs := later.map fun x => ⟨x.its.map move, move x.stop⟩, cuts := some (s, a) }

/-- Above this many short traces `shortTraces` gives up and says so. -/
def shortCap : Nat := 5000

/-- **The ways through loops that run fewer times than `buildTraces` shows.** A loop whose count is not a
constant runs any number of times from 1 on. From `unrollCount` on, what stands before and after the loop is
too far apart for one latency, and one trace stands for all counts; every smaller count is a way of its own.
Loops near each other, or inside each other, get every combination short enough for one latency: the runs
are cut in the order of their ends (the inner one first). A trace here shows enough bundles on either
side of its cuts for a whole block of the packer and its surroundings. The flag: there were more than
`shortCap`, so some are missing. -/
partial def shortTraces (p : Prog) (traces : Array Trace) : Array Trace × Bool := Id.run do
  let far := longestStretch p.info.toList + 2 * edgeWindow
  let mut out : Array Trace := #[]
  for t in traces do
    let runs := (t.runs.qsort fun x y =>
      x.stop < y.stop || (x.stop == y.stop && x.its.headD 0 > y.its.headD 0)).toList
    let mut todo : List ShortWay := [{ els := t.els, runs }]
    while !todo.isEmpty do
      let w := todo.headD { els := #[], runs := [] }
      todo := todo.drop 1
      if out.size > shortCap then return (out, true)
      if let some (a, b) := w.cuts then
        let part := w.els.extract (a - far) (b + far)
        let openL := a > far
        let openR := b + far < w.els.size
        out := out.push {
          els := (if openL then #[.barrier "start of the window before a loop"] else #[]) ++ part ++
            (if openR then #[.barrier "end of the window after a loop"] else #[])
          start := (part.findSome? El.idx?).getD t.start, openL, openR }
      let mut rest := w.runs
      while !rest.isEmpty do
        let r := rest.headD default
        rest := rest.drop 1
        -- (runs only move away from the last cut)
        if let some (_, b) := w.cuts then if r.its.headD 0 > b + far then break
        for k in [1:r.its.length] do
          if let some w' := w.cut p r k rest then todo := w' :: todo
  return (out, false)

/-- One short trace per taken jump to a label (`jmp`, `jmp.cc`), over the edge the traces of
`buildTraces` do not follow: up to `edgeWindow` bundles before the jump as a trace reaches it, the
jump, its two delay slots, and up to `edgeWindow` bundles from the target on, between barriers.
Of the paths that reach the jump, the first and the last one in `traces` are taken; further jumps
inside the window are not followed. -/
def takenTraces (p : Prog) (traces : Array Trace) : Array Trace := Id.run do
  let n := p.bundles.size
  let mut first : Std.HashMap Nat (Nat × Nat) := {}
  let mut last : Std.HashMap Nat (Nat × Nat) := {}
  for ti in [0:traces.size] do
    let els := traces[ti]!.els
    for q in [0:els.size] do
      if let some i := els[q]!.idx? then
        if (p.info[i]!.jump.bind (·.target)).isSome then
          if !first.contains i then first := first.insert i (ti, q)
          last := last.insert i (ti, q)
  let mut out : Array Trace := #[]
  for i in [0:n] do
    let some jp := p.info[i]!.jump | continue
    if jp.kind == .jsr then continue
    let some t := jp.target.bind p.labels.get? | continue
    let ways := match first.get? i, last.get? i with
      | some x, some y => if x == y then [x] else [x, y]
      | _, _ => []
    for (ti, q) in ways do
      let els := traces[ti]!.els
      let mut pre : List El := []
      for d in [1:edgeWindow + 1] do
        if d > q then break
        match els[q - d]! with
        | .b k => pre := .b k :: pre
        | .barrier _ => break
      let mut a : Array El := #[.barrier "start of the window before a jump"] ++ pre.toArray
      for k in [i, i + 1, i + 2] do
        if k < n then a := a.push (.b k)
      for d in [0:edgeWindow] do
        if t + d ≥ n then break
        a := a.push (.b (t + d))
        let bt := p.info[t + d]!
        if bt.done || bt.loopEnd > 0 || (bt.jump.map (!·.conditional)).getD false then break
      out := out.push { els := a.push (.barrier "end of the window after a jump"), start := i }
  return out

end Vspa.Timing
