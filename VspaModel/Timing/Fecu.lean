import VspaModel.Sx.Parse
import VspaModel.Timing.Rules
import VspaModel.Fecu.Config
/-
FECU commands in `.sx` code (docs/RULES.md, F1-fecu-command). Along a trace this keeps the constants that `mv gX, #` gives and what
`mvip` writes of them to the FECU's registers. At a write to `CTRL` it reports the rules of `Fecu.Config` that the command breaks.
A register whose content is not known (an address, a value from memory) leaves the rules open that look at it (`Fecu.rules_reads`).
-/
namespace Vspa.Timing
open Vspa.Sx Vspa.Fecu

/-- The register with the word index `i` of the IP space. -/
def fecuReg? (i : Nat) : Option Reg := Reg.all.find? fun r => r.offset == 4 * i

/-- The rules that are broken whatever the unknown registers hold. Which rules apply needs `CONFIG` and `CTRL`. -/
def knownViolations (known : List (Reg × Nat)) : List Rule :=
  if (known.lookup .config).isNone then [] else
  let s := ofList known
  ((rules s).filter fun r => r.reads.all (fun x => (known.lookup x).isSome) && !r.ok s)

/-- The cautions that a command calls for, as far as its registers are known. -/
def knownCautions (known : List (Reg × Nat)) : List Rule :=
  cautions.filter fun r => r.reads.all (fun x => (known.lookup x).isSome) && !r.ok (ofList known)

structure FecuSt where
  consts : List (String × Nat) := []
  regs : List (Reg × Nat) := []

private def reg (o : String) : String := lowerS (trimS o)

def FecuSt.value (c : FecuSt) (o : String) : Option Nat :=
  if isRegTok (trimS o) then c.consts.lookup (reg o) else (evalConst (trimS o)).map fun v => (v % 2 ^ 32).toNat

/-- One `mvip` write, with the constants from before its bundle. The second result: this is a write to `CTRL`. -/
def FecuSt.mvip (c0 c : FecuSt) (ops : List String) : FecuSt × Bool :=
  match ops with
  | ix :: v :: m =>
    let ix := trimS ix
    let i := if ix.startsWith "[" then c0.value (ix.replace "[" "" |>.replace "]" "") else c0.value ix
    match i with
    | none => ({ c with regs := [] }, false)   -- it can be any register
    | some i =>
      match fecuReg? i with
      | none => (c, false)
      | some r =>
        let rest := c.regs.filter (·.1 != r)
        let mask := match m with | [] => some (2 ^ 32 - 1) | x :: _ => c0.value x
        let old := if mask == some (2 ^ 32 - 1) then some 0 else c.regs.lookup r
        let new := do let v ← c0.value v; let m ← mask; let o ← old; return (o &&& (2 ^ 32 - 1 - m)) ||| (v &&& m)
        ({ c with regs := match new with | some x => (r, x) :: rest | none => rest }, r == .ctrl)
  | _ => (c, false)

def fecuTrace (p : Prog) (t : Trace) : Array Diag := Id.run do
  let mut out : Array Diag := #[]
  let mut c : FecuSt := {}
  for e in t.els do
    match e with
    | .barrier _ => c := {}
    | .b i =>
      let c0 := c
      for r in p.info[i]!.regWrites do c := { c with consts := c.consts.filter (·.1 != r) }
      for ins in p.bundles[i]!.insns do
        let (stem, sfx) := splitMnemonic ins.mnemonic
        let ops := ins.operands
        if stem == "mv" && sfx.isEmpty then
          if let [d, v] := ops then
            if isRegTok (trimS d) then
              if let some x := c0.value v then c := { c with consts := (reg d, x) :: c.consts.filter (·.1 != reg d) }
        else if stem == "mvip" && !isRegTok (trimS (ops.headD "")) then
          let (c', go) := c0.mvip c ops
          c := c'
          if go then
            let bad := knownViolations c.regs
            if !bad.isEmpty then
              -- a command for a part of a block is not modelled; a rule without evidence of harm is no error
              let part := bad.any (·.name == "whole-block")
              let sev := if part then .info else if bad.any (·.seen.isSome) then .error else .warning
              out := out.push ⟨p.file, p.line i, "F1-fecu-command", sev,
                (if part then "FECU command for a part of a block (not modelled)" else
                  "this FECU command is not one that the model accepts (docs/FECU.md), broken rules: " ++
                    ", ".intercalate (bad.map (·.name)))⟩
            for r in knownCautions c.regs do
              out := out.push ⟨p.file, p.line i, "F1-fecu-command", .warning,
                (if r.seen.isSome then "a start or end state over 31: the chip uses all six bits, the ISS drops the highest one" else
                  "a punctured or padded decode is right on the ISS, but nobody has seen it on a chip") ++ " (" ++ r.name ++ ", docs/FECU.md)"⟩
            c := { c with regs := c.regs.filter (·.1 != .ctrl) }
        else if (ops.headD "" |> trimS |> isRegTok) && stem != "cmp" then
          -- any other op with a register in front may write it
          c := { c with consts := c.consts.filter (·.1 != reg (ops.headD "")) }
  return out

/-- The FECU commands of a file. `vspa-check` runs this beside `checkSource`. -/
def checkFecu (file : String) (src : String) (defs : Defines) : Array Diag :=
  if (src.splitOn "mvip").length ≤ 1 then #[] else
  let pr := parseFile file src defs
  if pr.partialWhy.isSome then #[] else
  let prog := buildProg pr.prog pr.entries
  let traces := (buildTraces prog).1
  dedupe ((traces ++ takenTraces prog traces).flatMap (fecuTrace prog))

end Vspa.Timing
