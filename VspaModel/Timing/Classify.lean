/-
Instruction classes the timing rules care about. Everything else is "other" and
only occupies its bundle. Classification is by mnemonic stem (slot letter of
`ldA`/`setB`/`mvS`/… stripped), dotted suffixes and operand shape.
-/
import VspaModel.Basic
import VspaModel.Sx.Text
import VspaModel.Sx.Expr
import VspaModel.Target.Ip

namespace Vspa.Timing
open Vspa.Sx

/-- VRA pointer index: 0 rS0, 1 rS1, 2 rS2, 3 rV, 4 rSt. -/
abbrev Ptr := Nat

def ptrName : Ptr → String
  | 0 => "rS0" | 1 => "rS1" | 2 => "rS2" | 3 => "rV" | _ => "rSt"

def parsePtr (s : String) : Option Ptr :=
  match lowerS (trimS s) with
  | "rs0" => some 0 | "rs1" => some 1 | "rs2" => some 2 | "rv" => some 3 | "rst" => some 4
  | _ => none

inductive JumpKind where
  | jmp | jsr | rts
  deriving BEq, Repr, Inhabited

structure Jump where
  kind : JumpKind
  conditional : Bool
  target : Option String
  deriving Repr, Inhabited

/-- Per-bundle summary of everything the checker looks at. -/
structure BInfo where
  rdPorts   : List Nat := []
  /-- AU op (`rmad cmad rmac cmac maf mads mafac dif`, with or without `.sau`). -/
  auOp      : Bool := false
  /-- Consumes `V[n-1]` (accumulates onto the previous op's result). -/
  accOp     : Bool := false
  /-- Consumes `V[n-4]` (feedback of the op four bundles earlier). -/
  fbOp      : Bool := false
  sauOp     : Bool := false
  /-- `clr.au`: enters the AU pipeline like an op (a wr ≥ 4 bundles later writes its +0) but reads
  no S registers, so only the wr rules (T2) count it, not the rd rules (T1). -/
  clrAu     : Bool := false
  wrAU      : Bool := false
  wrSAU     : Bool := false
  /-- DMEM line load into the internal data register (explicit destination). -/
  vload     : Bool := false
  /-- Scalar load with implicit destination (same memory pipeline); destination reg. -/
  sload     : Option String := none
  /-- `ld.<Rmode> Rn` commits (register numbers). -/
  commits   : List Nat := []
  vstore    : Bool := false
  fnop      : Bool := false
  nonFnop   : Nat := 0
  setSmode  : Bool := false
  setPrec   : Bool := false
  /-- `set.VRAptr`: pointer and value (`none` = not a constant). -/
  ptrSets   : List (Ptr × Option Int) := []
  incrSets  : List (Ptr × Option Int) := []
  fillV     : Bool := false
  /-- Operands of a `set.loop` in this bundle. -/
  setLoop   : Option (List String) := none
  loopBegin : Nat := 0
  loopEnd   : Nat := 0
  loopStop  : Bool := false
  jump      : Option Jump := none
  done      : Bool := false
  ccUse     : Bool := false
  ccSet     : Bool := false
  /-- Registers read as sources (for the scalar-load use rule). -/
  regReads  : List String := []
  /-- `jsr gX` / `jmp gX`: the register it jumps through (read one bundle early, T17-jump-reg). -/
  jumpReg   : Option String := none
  /-- Registers written by a destination operand (ALU-like ops, loads), lower case. -/
  regWrites : List String := []
  /-- A scalar op whose result lands late: (destination, L), usable from the L-th bundle
  (`ld`/`ldh`/`mpy` 4, `div`/`mod` 7, a slow-range `mvip` read and `mv.w`/`mv.h gX, [rS0]` 2). -/
  late      : List (String × Nat) := []
  deriving Inhabited

def ccNames : List String :=
  ["eq", "ne", "gt", "ge", "lt", "le", "hi", "hs", "lo", "ls", "mi", "pl", "cs", "cc", "vs", "vc"]

/-- Split a mnemonic into lower-case stem (slot letter removed) and lower-case suffixes. -/
def splitMnemonic (m : String) : String × List String :=
  match m.splitOn "." with
  | [] => ("", [])
  | b :: sfx =>
    let bl := b.toList
    let stem :=
      match bl.getLast? with
      | some c =>
        if bl.length ≥ 3 && (c == 'A' || c == 'B' || c == 'C' || c == 'S' || c == 'D') then
          String.ofList bl.dropLast
        else b
      | none => b
    (lowerS stem, sfx.map lowerS)

def auStems : List String := ["rmad", "cmad", "rmac", "cmac", "maf", "mads", "mafac", "dif", "dit"]
def sauStems : List String := ["rcp", "rrt", "srt", "padd"]

def isRegTok (s : String) : Bool :=
  match (lowerS s).toList with
  | 'a' :: 's' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | 'g' :: ds | 'a' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | _ => false

/-- Register-like identifiers (`g3`, `a12`, `as6`) occurring in an operand string. -/
def regsIn (s : String) : List String := Id.run do
  let mut out : List String := []
  let mut cs := s.toList
  let mut fuel := cs.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    match cs with
    | [] => break
    | c :: r =>
      if isIdStart c then
        let id := cs.takeWhile isIdChar
        let n := String.ofList id
        if isRegTok n then out := out ++ [lowerS n]
        cs := cs.drop id.length
      else cs := r
  return out

def commitReg (ops : List String) : Option Nat :=
  match ops with
  | [o] =>
    match (trimS o).toList with
    | ['R', d] | ['r', d] => if d.isDigit && d.toNat - '0'.toNat < 8 then some (d.toNat - '0'.toNat) else none
    | _ => none
  | _ => none

/-- `mv.w gX, [rS0]` / `mv.h gX, [rS0]`: a scalar read of a VRA element. -/
def isVraRead (stem : String) (sfx ops : List String) : Bool :=
  stem == "mv" && (sfx == ["w"] || sfx == ["h"]) && ops.length == 2 &&
    isRegTok (trimS (ops.headD "")) &&
    ((lowerS (trimS (ops.getD 1 ""))).toList.filter (· != ' ')) == "[rs0]".toList

def addInsn (b : BInfo) (ins : SxInsn) : BInfo := Id.run do
  let (stem, sfx) := splitMnemonic ins.mnemonic
  let ops := ins.operands
  let op0 := (ops.headD "").toList
  let firstIsMem := op0.head? == some '['
  let mut b := b
  if stem != "fnop" && stem != "loop_begin" && stem != "loop_end" then
    b := { b with nonFnop := b.nonFnop + 1 }
  -- condition codes
  if sfx.any (fun s => ccNames.contains s) then b := { b with ccUse := true }
  if stem == "cmp" || stem == "btst" || sfx.contains "ucc" ||
     (stem == "mv" && lowerS (ops.headD "") == "cc") then
    b := { b with ccSet := true }
  -- source registers (heuristic: first operand is a destination for ALU-like ops)
  let destFirst := !(stem == "cmp" || stem == "btst" || stem.startsWith "st" ||
    stem == "jmp" || stem == "jsr" || stem == "set" || stem == "fill" || stem == "rd" ||
    stem == "wr") && isRegTok (ops.headD "")
  -- `xtrm aU, gX` / `xtrm aU` / `xtrm gX`: every operand is a result, none is read
  let srcOps := if stem == "xtrm" then [] else if destFirst then ops.drop 1 else ops
  b := { b with regReads := b.regReads ++ srcOps.flatMap regsIn }
  if stem == "xtrm" then
    b := { b with regWrites := b.regWrites ++ (ops.map (lowerS ∘ trimS)).filter isRegTok }
  else if destFirst then b := { b with regWrites := b.regWrites ++ [lowerS (trimS (ops.headD ""))] }
  -- `mv.w` / `mv.h gX, [rS0]`: the VRA element reaches gX from the 2nd bundle on (🧪 ISS
  -- 2026-12-22, docs/RULES.md T17-vra-read-use)
  if isVraRead stem sfx ops then
    b := { b with late := b.late ++ [(lowerS (trimS (ops.headD "")), 2)] }
  -- late results (BACKEND.md §5.3 and the oracle WAW probe, 🧪 ISS 2026-12-21)
  if (stem == "mpy" || stem == "div" || stem == "mod") && destFirst then
    b := { b with late := b.late ++ [(lowerS (trimS (ops.headD "")), if stem == "mpy" then 4 else 7)] }
  -- a slow-range `mvip` read (word index 0x40..0xFF, immediate): gX is seen from the 2nd bundle
  -- on (🧪 ISS 2026-12-21 and silicon, MACHINE.md "IP registers")
  if stem == "mvip" && destFirst && ops.length ≥ 2 then
    if let some v := Vspa.Sx.evalConst (trimS (ops[1]!)) then
      if Vspa.Target.vspa2Ip.slow v.toNat && v ≥ 0 then
        b := { b with late := b.late ++ [(lowerS (trimS (ops.headD "")), 2)] }
  match stem with
  | "rd" =>
    let ps := ops.filterMap fun o =>
      match lowerS (trimS o) with
      | "s0" => some 0 | "s1" => some 1 | "s2" => some 2 | _ => none
    return { b with rdPorts := b.rdPorts ++ ps }
  | "wr" =>
    if sfx.head? == some "fn" || sfx.head? == some "fn1" then return { b with wrSAU := true }
    else return { b with wrAU := true }
  | "fnop" => return { b with fnop := true }
  | "fill" => return { b with fillV := true }
  | "loop_begin" => return { b with loopBegin := b.loopBegin + 1 }
  | "loop_end" => return { b with loopEnd := b.loopEnd + 1 }
  | "loop_stop" => return { b with loopStop := true }
  | "done" => return { b with done := true }
  | "rts" => return { b with jump := some ⟨.rts, false, none⟩ }
  | "jmp" | "jsr" =>
    let cond := sfx.any (fun s => ccNames.contains s)
    let k := if stem == "jmp" then JumpKind.jmp else .jsr
    let jr := (ops.head?.map (fun o => lowerS (trimS o))).filter isRegTok
    return { b with jump := some ⟨k, cond, ops.head?⟩, jumpReg := jr }
  | "stld" => return { b with vload := true, vstore := true }
  | "ld" =>
    if sfx.contains "ippu" || sfx.contains "vcpu" then return b
    match commitReg ops with
    | some r => if !sfx.isEmpty then return { b with commits := b.commits ++ [r] } else pure ()
    | none => pure ()
    if firstIsMem then return { b with vload := true }
    else if !ops.isEmpty then
      let r := lowerS (trimS (ops.headD ""))
      return { b with sload := some r, late := b.late ++ [(r, 4)] }
    else return b
  | "ldh" | "ldm" =>
    if ops.isEmpty then return b
    let r := lowerS (trimS (ops.headD ""))
    return { b with sload := some r, late := b.late ++ (if stem == "ldh" then [(r, 4)] else []) }
  | "st" =>
    if sfx.contains "ippu" || sfx.contains "vcpu" then return b
    if firstIsMem && (ops.length == 1 || sfx.contains "high" || sfx.contains "low") then
      return { b with vstore := true }
    return b
  | "clr" =>
    -- `clr.au` enters the AU pipeline like rmad/cmad: a wr ≥ 4 bundles later writes its result
    -- (+0). Same treatment as Machine/Run.lean `phaseAU` (🧪 ISS-validated machine model,
    -- mask.sx / timedomain.sx diffs). It reads no S registers, hence its own flag.
    if sfx == ["au"] && ops.isEmpty then return { b with clrAu := true }
    return b
  | "set" =>
    match sfx with
    | ["smode"] => return { b with setSmode := true }
    | ["prec"] => return { b with setPrec := true }
    | ["loop"] => return { b with setLoop := some ops }
    | ["vraptr"] | ["vraincr"] =>
      let isPtr := sfx == ["vraptr"]
      let pairs : List (Ptr × Option Int) :=
        match ops with
        | [p, v] =>
          match parsePtr p with
          | some k => [(k, evalConst v)]
          | none => []
        | [v0, v1, v2, v3, v4] => [(0, evalConst v0), (1, evalConst v1), (2, evalConst v2),
                                   (3, evalConst v3), (4, evalConst v4)]
        | _ => []
      if isPtr then return { b with ptrSets := b.ptrSets ++ pairs }
      else return { b with incrSets := b.incrSets ++ pairs }
    | _ => return b
  | "mv" =>
    if sfx == ["vraptr"] then
      match ops.head? >>= parsePtr with
      | some k => return { b with ptrSets := b.ptrSets ++ [(k, none)] }
      | none => return b
    return b
  | _ =>
    if ops.isEmpty && auStems.contains stem then
      return { b with auOp := true,
                      accOp := b.accOp || stem == "rmac" || stem == "cmac" || stem == "mafac",
                      fbOp := b.fbOp || stem == "maf" || stem == "mafac" }
    if ops.isEmpty && sauStems.contains stem then return { b with sauOp := true }
    return b

def classify (bd : Bundle) : BInfo := bd.insns.foldl addInsn {}

end Vspa.Timing
