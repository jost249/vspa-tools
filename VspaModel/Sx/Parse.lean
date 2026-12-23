/-
`.sx` text → `SxProgram`. One (preprocessed) source line = one VLIW bundle;
instructions are separated by `;`, labels `NAME:` prefix a line or stand alone and
attach to the next bundle. Directives are dropped except for the bookkeeping the
checker needs (`.section`, `.global`, `.type … @function`). `.quad`/`.word`/`.long`
in a text section are kept as one opaque bundle each (raw instruction words).
GNU-as macros (`.macro`, `.rept`, `.if`) are not expanded: the file is flagged as
only partially parsed.
-/
import VspaModel.Basic
import VspaModel.Sx.Text
import VspaModel.Sx.Preprocess

namespace Vspa.Sx

structure ParseResult where
  prog      : SxProgram
  diags     : Array Diag
  /-- Symbols declared `.global` or `.type … @function`: entry points with a clean pipeline. -/
  entries   : List String
  /-- Set when the file uses constructs the front end does not expand (GNU-as macros). -/
  partialWhy : Option String := none

/-- `NAME:` labels at the start of a line; returns labels and the remainder. -/
partial def takeLabels (s : Chars) (acc : List String := []) : List String × Chars :=
  let s := trimL s
  let sym := s.takeWhile isSymChar
  if sym.isEmpty then (acc.reverse, s) else
  match s.drop sym.length with
  | ':' :: r =>
    match r with
    | ':' :: _ => (acc.reverse, s)
    | _ => takeLabels r (String.ofList sym :: acc)
  | _ => (acc.reverse, s)

def parseInsn (s : Chars) : Option SxInsn :=
  let s := trimC s
  if s.isEmpty then none else
  let mn := s.takeWhile (fun c => !isSpace c)
  let rest := trimC (s.drop mn.length)
  let ops := if rest.isEmpty then [] else
    (splitTop rest ',').map (fun o => String.ofList (trimC o)) |>.filter (· != "")
  some ⟨String.ofList mn, ops⟩

/-- The assembler treats `#` (at the start or after a blank/`;`) as a line comment;
cpp has already consumed real directives at line start. -/
def cutHashComment (s : Chars) : Chars := Id.run do
  let mut out : Array Char := #[]
  let mut prev : Char := ' '
  for c in s do
    if c == '#' && (isSpace prev || prev == ';') then break
    out := out.push c
    prev := c
  return out.toList

/-- Whether a section holds code when it is first named: by its name, or by the flag `x`. -/
private def codeSection (name : String) (flags : String) : Bool :=
  name == ".text" || name.startsWith ".text." || name == "text" || name == ".init" || name == ".fini" ||
    (flags.startsWith "\"" && flags.toList.contains 'x')

private def dataDirectives : List String := [".quad", ".word", ".long", ".int", ".dword"]

def parseLines (file : String) (lines : Array PPLine) : ParseResult := Id.run do
  let mut bundles : Array Bundle := #[]
  let mut diags : Array Diag := #[]
  let mut entries : List String := []
  let mut inText := true
  let mut ippu := false
  let mut secs : List (String × Bool) := []   -- the sections named so far: code or not
  let mut inMacro := false
  let mut partialWhy : Option String := none
  let mut pending : List String := []
  for ln in lines do
    let t := trimC (cutHashComment ln.text)
    if t.isEmpty then continue
    if inMacro then
      if startsWithC t ".endm".toList then inMacro := false
      continue
    let (labs, rest) := takeLabels t
    let rest := trimC rest
    if inText then pending := pending ++ labs
    match rest with
    | [] => pure ()
    | '.' :: _ =>
      let dname := String.ofList (rest.takeWhile (fun c => !isSpace c))
      let darg := trimC (rest.drop dname.length)
      let args := (splitTop darg ',').map (fun a => String.ofList (trimC a))
      match dname with
      | ".section" =>
        let n := (args.headD "").replace "\"" ""
        -- a section keeps the attributes of its first `.section`; code named in IPPU mode is an
        -- IPPU program, like `.itext` (another ISA)
        let code := (secs.lookup n).getD (codeSection n (args.getD 1 ""))
        secs := (n, code) :: secs
        inText := code && !ippu
      | ".text" => inText := !ippu
      | ".vcpu" => ippu := false; inText := true
      | ".ippu" => ippu := true; inText := false   -- IPPU program: a different ISA
      | ".data" | ".bss" | ".rodata" => inText := false
      | ".global" | ".globl" =>
        entries := entries ++ args.filter (· != "")
      | ".type" =>
        if args.length ≥ 2 && (args[1]!.splitOn "function").length > 1 then
          entries := entries ++ [args.headD ""]
      | ".macro" =>
        inMacro := true
        if partialWhy.isNone then
          partialWhy := some "uses GNU-as .macro (not expanded)"
          diags := diags.push ⟨file, ln.line, "SX-asm-macro", .info,
            "GNU-as macros are not expanded; timing rules are not applied to this file"⟩
      | ".rept" | ".if" | ".ifdef" | ".ifndef" | ".ifb" | ".irp" =>
        if partialWhy.isNone then
          partialWhy := some s!"uses GNU-as {dname} (not expanded)"
          diags := diags.push ⟨file, ln.line, "SX-asm-macro", .info,
            s!"GNU-as {dname} is not expanded; timing rules are not applied to this file"⟩
      | d =>
        if inText && dataDirectives.contains d then
          bundles := bundles.push ⟨ln.line, pending, [⟨d, args⟩]⟩
          pending := []
    | _ =>
      if !inText then continue
      let insns := (splitTop rest ';').filterMap parseInsn
      if insns.isEmpty then continue
      for ins in insns do
        if ins.mnemonic.toList.any (fun c => c == ':') then
          diags := diags.push ⟨file, ln.line, "SX-syntax", .warning,
            s!"unexpected ':' in instruction '{ins.mnemonic}'"⟩
      bundles := bundles.push ⟨ln.line, pending, insns⟩
      pending := []
  return { prog := ⟨file, bundles⟩, diags, entries, partialWhy }

/-- Preprocess and parse a whole file. -/
def parseFile (file : String) (src : String) (defs : Defines) : ParseResult :=
  let pp := preprocess file src defs
  let r := parseLines file pp.lines
  { r with diags := pp.diags ++ r.diags }

end Vspa.Sx
