/-
Front door of the checker: file text → diagnostics.
-/
import VspaModel.Sx.Parse
import VspaModel.Timing.Trace
import VspaModel.Timing.Rules

namespace Vspa.Timing
open Vspa.Sx

/-- Source lines carrying `lint:ok` or `vspa-check: ok` in a comment: warnings and
infos on them are suppressed (errors never are). -/
def okLines (src : String) : List Nat := Id.run do
  let mut out : List Nat := []
  let mut n := 0
  for l in src.splitOn "\n" do
    n := n + 1
    if (l.splitOn "lint:ok").length > 1 || (l.splitOn "vspa-check: ok").length > 1 then
      out := n :: out
  return out

/-- The rules that say "nobody uses this result". On a way with fewer iterations that is no finding: a loop
starts work for its next iteration, and the last one's stays unused. -/
def unusedRules : List String := ["T1-rd-dead", "T2-op-no-wr", "T3-ld-lost"]

def checkSource (file : String) (src : String) (defs : Defines) : Array Diag :=
  let ok := okLines src
  (checkSource' file src defs).filter fun d => d.severity == .error || !ok.contains d.line
where
  checkSource' (file : String) (src : String) (defs : Defines) : Array Diag :=
  let pr := parseFile file src defs
  match pr.partialWhy with
  | some _ => dedupe pr.diags
  | none =>
    let prog := buildProg pr.prog pr.entries
    let (traces, capL) := buildTraces prog
    let (short, capS) := shortTraces prog traces
    let shortD := checkTraces prog (short ++ short.flatMap fun t => takenTraces prog #[t])
    let cap := capL || capS
    let capD : Array Diag := if cap then
      #[⟨file, 0, "I-trace-cap", .info,
        s!"a trace exceeded {traceCap} bundles, or there are more than {shortCap} ways through short loops; the rest was not analysed"⟩] else #[]
    dedupe (pr.diags ++ staticRules prog ++
      checkTraces prog (traces ++ takenTraces prog traces) ++
      shortD.filter (!unusedRules.contains ·.rule) ++ capD)

end Vspa.Timing

namespace Vspa.Timing
open Vspa.Sx

/-- Human-readable dump of the traces (for `vspa-check --trace`). -/
def dumpTraces (file : String) (src : String) (defs : Defines) : String := Id.run do
  let pr := parseFile file src defs
  let prog := buildProg pr.prog pr.entries
  let (traces, _) := buildTraces prog
  let traces := traces ++ takenTraces prog traces ++ (shortTraces prog traces).1
  let mut out := ""
  for t in traces do
    out := out ++ s!"== trace from line {prog.line t.start}\n"
    let mut k := 0
    for e in t.els do
      match e with
      | .b i =>
        let b := prog.bundles[i]!
        let txt := "; ".intercalate (b.insns.map fun ins => ins.mnemonic ++ " " ++ ", ".intercalate ins.operands)
        out := out ++ s!"{k}\tL{b.line}\t{txt}\n"
      | .barrier why => out := out ++ s!"{k}\t--- barrier: {why}\n"
      k := k + 1
  return out

end Vspa.Timing
