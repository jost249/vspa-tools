/-
`vspa-check [--json] [-v] [--strict] [--error RULE] [-DNAME[=VAL]] [--au-count N] files…`

Static timing / hazard checker for hand-written VSPA2 `.sx`. Prints one
`Diag.render` line per finding (errors and warnings; infos with `-v`), or a JSON
array with `--json`. Exit code 1 if any error was found, 2 on usage errors.

`--strict` is for generated code (compiler and backend gates): the rules in `strictRules`
report errors instead of warnings. Hand-written kernels break them on purpose (software
pipelining reads the old value of a register on purpose), so they stay warnings by default.
`--error RULE` (repeatable) makes one rule's warnings errors.
-/
import VspaModel.Timing.Check
import VspaModel.Timing.Fecu

open Vspa Vspa.Sx Vspa.Timing

def jsonEsc (s : String) : String :=
  s.foldl (fun acc c =>
    acc ++ match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t"
      | c => if c.toNat < 32 then "?" else c.toString) ""

def Diag.toJson (d : Diag) : String :=
  let sev := match d.severity with | .error => "error" | .warning => "warning" | .info => "info"
  "{\"file\":\"" ++ jsonEsc d.file ++ "\",\"line\":" ++ toString d.line ++
  ",\"rule\":\"" ++ jsonEsc d.rule ++ "\",\"severity\":\"" ++ sev ++
  "\",\"msg\":\"" ++ jsonEsc d.msg ++ "\"}"

/-- Rules that `--strict` turns into errors (docs/RULES.md, "Strict mode"). -/
def strictRules : List String := ["T12-lds-use", "T17-vincr-twice", "T3-scalar-ld-data",
  "T5-wr-prec", "T16-nco-s1", "T19-vra-unknown"]

structure Opts where
  json : Bool := false
  /-- Rules whose warnings are errors (`--strict`, `--error RULE`). -/
  errorRules : List String := []
  trace : Bool := false
  verbose : Bool := false
  auCount : Nat := 16
  defs : List (String × String) := []
  files : List String := []

partial def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--json" :: r, o => parseArgs r { o with json := true }
  | "--trace" :: r, o => parseArgs r { o with trace := true }
  | "-v" :: r, o => parseArgs r { o with verbose := true }
  | "--strict" :: r, o => parseArgs r { o with errorRules := o.errorRules ++ strictRules }
  | "--error" :: rule :: r, o => parseArgs r { o with errorRules := o.errorRules ++ [rule] }
  | "--au-count" :: n :: r, o =>
    match n.toNat? with
    | some k => parseArgs r { o with auCount := k }
    | none => .error s!"bad --au-count {n}"
  | a :: r, o =>
    if a.startsWith "-D" then
      let body := String.ofList (a.toList.drop 2)
      match body.splitOn "=" with
      | [n] => parseArgs r { o with defs := o.defs ++ [(n, "1")] }
      | n :: v => parseArgs r { o with defs := o.defs ++ [(n, "=".intercalate v)] }
      | [] => parseArgs r o
    else if a.startsWith "-" then .error s!"unknown option {a}"
    else parseArgs r { o with files := o.files ++ [a] }

def usage : String :=
  "usage: vspa-check [--json] [-v] [--trace] [--strict] [--error RULE] [-DNAME[=VAL]] [--au-count N] file.sx …"

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e => IO.eprintln e; IO.eprintln usage; return 2
  | .ok o =>
    if o.files.isEmpty then IO.eprintln usage; return 2
    let defs := o.defs.foldl (fun (m : Defines) (n, v) => m.insert n ⟨none, v.toList⟩)
      (predefined o.auCount)
    let mut all : Array Diag := #[]
    for f in o.files do
      match ← (IO.FS.readFile f).toBaseIO with
      | .ok src =>
        if o.trace then IO.print (dumpTraces f src defs)
        all := all ++ checkSource f src defs ++ checkFecu f src defs
      | .error e => all := all.push ⟨f, 0, "SX-io", .error, s!"cannot read file: {e}"⟩
    all := all.map fun d =>
      if d.severity == .warning && o.errorRules.contains d.rule then { d with severity := .error }
      else d
    let shown := if o.verbose then all else all.filter (·.severity != .info)
    if o.json then
      IO.println ("[" ++ ",\n".intercalate (shown.toList.map Diag.toJson) ++ "]")
    else
      for d in shown do IO.println d.render
    let ne := (all.filter (·.severity == .error)).size
    let nw := (all.filter (·.severity == .warning)).size
    IO.eprintln s!"vspa-check: {o.files.length} file(s), {ne} error(s), {nw} warning(s)"
    return (if ne > 0 then 1 else 0)
