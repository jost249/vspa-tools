/-
`vspa-as [--hex] [-o FILE [--section NAME]] [-DNAME[=VAL]] FILE`

Our VSPA2 assembler (toolchain layer T1). Input: assembler source after the C preprocessor
(`.sl`/`.s`), or a self-contained `.sx` (run through `Sx.preprocess`, which does not follow
`#include`). Output: the bytes of every section, as vspa2-as would put them into its object
(relocated symbol fields are left 0, as vspa2-as leaves them for the linker).

* default / `--hex`: one line per section, `<name> <size> <hex bytes>`;
* `-o FILE`: the ELF relocatable object, as vspa2-as writes it (`Elf.object`);
* `-o FILE --section NAME`: the raw bytes of one section.

A bundle whose operations don't go together is an error (`Pack.legalBundle`). Without that check the encoder would drop an operation beside `fnop`, or put two
into one field. vspa2-as refuses nearly all of these too. We also refuse a few that it takes: `fnop; wr.fftn`, where it drops the `wr` without a word, and
`clr R0; ld R0`, for which it has a second encoding of `ld Rn` that our table lacks.

`lake build vspa-as` does not check the theorems about the instruction table (`decode_sound`, `decode_complete`, `decode_encode`): they are in
`Encode/RecordTable.lean`, which no program imports. `lake build VspaModel.Encode.RecordTable` checks them.
-/
import VspaModel.Encode.Elf
import VspaModel.Pack.Legal
import VspaModel.Sx.Preprocess

open Vspa Vspa.Encode

structure Opts where
  out : Option String := none
  sect : Option String := none
  defs : List (String × String) := []
  file : Option String := none

partial def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--hex" :: r, o => parseArgs r o
  | "-o" :: f :: r, o => parseArgs r { o with out := some f }
  | "--section" :: s :: r, o => parseArgs r { o with sect := some s }
  | a :: r, o =>
    if a.startsWith "-D" then
      let d := (a.drop 2).toString
      match d.splitOn "=" with
      | [n] => parseArgs r { o with defs := o.defs ++ [(n, "1")] }
      | n :: v => parseArgs r { o with defs := o.defs ++ [(n, "=".intercalate v)] }
      | [] => parseArgs r o
    else if a.startsWith "-" then .error s!"unknown option {a}"
    else parseArgs r { o with file := some a }

def hexOf (b : ByteArray) : String :=
  b.toList.foldl (fun s x =>
    let h := (Nat.toDigits 16 x.toNat)
    s ++ String.ofList (if h.length == 1 then '0' :: h else h)) ""

/-- What is wrong with a bundle that is not legal. -/
def whyNot (ops : List Pack.MOp) : String :=
  let control := ["rts", "loop_begin", "loop_end", "swbreak", "break", "fnop"]
  let twice := control.filter fun m => (ops.filter (mnLower ·.text == m)).length > 1
  if ops.any (·.isFnop) && ops.any (fun o => !control.contains (mnLower o.text)) then
    "fnop fills the word, and only rts, loop_begin, loop_end or swbreak can stand beside it"
  else if !twice.isEmpty then s!"{", ".intercalate twice} twice"
  else if ops.any (·.rvWrite) then
    "two operations need the same part of the instruction word, or one that writes [rV] stands beside a store or a wr"
  else "two operations need the same part of the instruction word, or may not stand together"

/-- The first bundle that is not legal, with its line. -/
def illegal (st : St) : Option String :=
  let ctx : Ctx := { vidx := formIndex false, iidx := formIndex true }
  st.secs.toList.findSome? fun (_, items) => items.toList.findSome? fun
    | .bundle b =>
      let ops := b.ops.map (Pack.mkOp ctx b.syms)
      if Pack.legalBundle ops then none else some s!"line {b.line}: `{"; ".intercalate b.ops}` can't be one bundle: {whyNot ops}"
    | _ => none

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e => IO.eprintln e; return 2
  | .ok o =>
    let some file := o.file | IO.eprintln "usage: vspa-as [--hex] [-o FILE [--section NAME]] FILE"; return 2
    let src ← IO.FS.readFile file
    let text :=
      if file.endsWith ".sx" then
        let defs := o.defs.foldl (fun d (n, v) => d.insert n ⟨none, v.toList⟩) (Sx.predefined 16)
        let r := Sx.preprocess file src defs
        "\n".intercalate (r.lines.toList.map fun (l : Sx.PPLine) => String.ofList l.text)
      else src
    match assembleFull text with
    | .error e => IO.eprintln s!"{file}: {e}"; return 1
    | .ok (st, secs) =>
      -- an unsupported directive is an error: dropping it silently changes the object
      if !st.unsupported.isEmpty then
        for (ln, s) in st.unsupported do IO.eprintln s!"{file}:{ln}: error: unsupported directive: {s}"
        return 1
      if let some e := illegal st then IO.eprintln s!"{file}: {e}"; return 1
      for (ln, s) in st.warnings do IO.eprintln s!"{file}:{ln}: warning: {s}"
      match o.out, o.sect with
      | some f, some sect =>
        match secs.find? (·.1 == sect) with
        | some (_, r) => IO.FS.writeBinFile f r.bytes; return 0
        | none => IO.eprintln s!"no section {sect}"; return 1
      | some f, none =>
        match Elf.object st secs with
        | .ok b => IO.FS.writeBinFile f b; return 0
        | .error e => IO.eprintln s!"{file}: {e}"; return 1
      | none, _ =>
        for (n, r) in secs do IO.println s!"{n} {r.bytes.size} {hexOf r.bytes}"
        return 0
