/-
The ELF32 relocatable object `vspa-as` writes: the same file vspa2-as writes for the corpus
(docs/ENCODING.md §8 has the rules and how they were found).

* header: ELF32 LE, `ET_REL`, machine 0x40c8, flags 0x402;
* sections: code and data (`.text`, `.data`, `.bss` first, then others in order of appearance;
  dropped: empty ones and those with nothing but `.space`), with the attributes of `Asm.setSection`, each followed by its `.rela.*`, then `.mw_info`, `.shstrtab`, `.symtab`,
  `.strtab`;
* symbols: null, section symbols of `.text/.data/.bss`, in creation order the local symbols (labels,
  `.set` names, `__align_N`) and the section symbols of the other sections, that of an
  `.itext` which `.ippu` created, that of `.mw_info`, then the global symbols (`.global`, common, and every undefined name) in creation order;
* `.mw_info` (processor-specific, type 0x70000003): one record per `.align` (`03`, symbol, pad
  bytes), then per symbol in creation order: functions and global code labels (`00 ff 03`,
  symbol), common symbols (`00`, log2 alignment, `01`, symbol) and `@object` symbols, local or
  global (`00 ff 01`, symbol);
* `.bss` and `@nobits` sections have no file bytes; data relocations (`.word sym + c`) are against the symbol,
  with addend 2·c and type 12 (`.word`), 2 (`.short`) or 1 (`.byte`);
* the section-name table shares suffixes (`.text` is the tail of `.rela.text`), the symbol-name
  table does not;
* file layout: header, section contents back to back, section headers (4-aligned), `.symtab`,
  `.strtab`, then the relocation sections (each 4-aligned).
-/
import VspaModel.Encode.Asm

namespace Vspa.Encode.Elf

open Vspa.Encode

def u8 (x : Nat) : List UInt8 := [(x % 256).toUInt8]
def u16 (x : Nat) : List UInt8 := le x 2
def u32 (x : Nat) : List UInt8 := le x 4
def i32 (x : Int) : List UInt8 := le (x % (2 ^ 32 : Nat)).toNat 4

/-- A string table with suffix sharing: a string that is the tail of another one points into it.
Returns the bytes and the offset of every string. -/
def strtab (names : Array String) (share := true) : ByteArray × Std.HashMap String Nat := Id.run do
  let mut uniq : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for n in names do
    if n != "" && !seen.contains n then uniq := uniq.push n; seen := seen.insert n
  let host (s : String) : Option String :=
    if share then uniq.find? fun t => t.length > s.length && t.endsWith s else none
  let mut bytes : Array UInt8 := #[0]
  let mut off : Std.HashMap String Nat := Std.HashMap.ofList [("", 0)]
  for n in uniq do
    if (host n).isNone then
      off := off.insert n bytes.size
      bytes := bytes ++ n.toUTF8.toList.toArray ++ #[0]
  for n in uniq do
    if let some t := host n then
      -- the longest string n is a tail of, which itself is laid out
      let t := (uniq.filter fun u => (host u).isNone && u.endsWith n).foldl
        (fun a u => if u.length > a.length then u else a) t
      off := off.insert n (off.getD t 0 + (t.utf8ByteSize - n.utf8ByteSize))
  return (⟨bytes⟩, off)

structure Shdr where
  name : String
  type : Nat
  flags : Nat := 0
  data : ByteArray := ByteArray.empty
  link : Nat := 0
  info : Nat := 0
  align : Nat := 1
  entsize : Nat := 0

/-- The alignment of a section: its largest `.align`, at least 8 for VCPU code,
4 for IPPU code and 1 for data. -/
def secAlign (a : SecAttr) (items : Array Item) : Nat :=
  items.foldl (fun al it => match it with | .align n _ _ _ => max al n | _ => al)
    (if a.flags &&& flagIppu != 0 then 4 else if a.flags &&& flagX != 0 then 8 else 1)

/-- Whether vspa2-as writes the section: a label, an `.align`, an operation or data in it.
`.space` alone is not enough. -/
def written (items : Array Item) : Bool :=
  items.any fun it => match it with
    | .label _ | .align .. | .bundle _ | .ippu _ => true
    | .data bs _ _ _ space => !space && !bs.isEmpty
    | _ => false

def sym (name typ bind val size shndx : Nat) : List UInt8 :=
  u32 name ++ u32 val ++ u32 size ++ u8 (bind * 16 + typ) ++ u8 0 ++ u16 shndx

/-- The object file for assembled source. -/
def object (st : St) (secs : Array (String × SecOut)) : Except String ByteArray := do
  -- sections kept, in vspa2-as order
  let pre := [".text", ".data", ".bss"]
  let itemsOf (name : String) := ((st.secs.find? (·.1 == name)).map (·.2)).getD #[]
  let keep := secs.filter fun (name, _) => written (itemsOf name)
  let ordered := (keep.filter (pre.contains ·.1)).qsort (fun a b => pre.idxOf a.1 < pre.idxOf b.1)
    ++ keep.filter (!pre.contains ·.1)
  -- section header indices
  let mut idx : Std.HashMap String Nat := {}
  let mut n := 1
  for (name, o) in ordered do
    idx := idx.insert name n
    n := n + (if o.relocs.isEmpty then 1 else 2)
  -- symbol definitions
  let mut defn : Std.HashMap String (Nat × Nat) := {}      -- shndx, value
  let mut size : Std.HashMap String Nat := {}
  let mut alignPad : Std.HashMap String Nat := {}
  for (name, o) in ordered do
    let k := idx.getD name 0
    for (l, a) in o.marks.labels.toList do defn := defn.insert l (k, a)
    for (s, a, pad) in o.marks.aligns do
      defn := defn.insert s (k, a); alignPad := alignPad.insert s pad
  for (_, o) in secs do
    for (s, e, dot) in o.marks.sizes do
      let env := o.marks.labels.fold (fun m l a => m.insert l (a : Int)) st.syms |>.insert "." dot
      match evalExpr env e with
      | .ok v => size := size.insert s v.toNat
      | .error _ => throw s!".size {s}: cannot evaluate {e.quote}"
  for nm in st.absolute do
    defn := defn.insert nm (0xfff1, (((st.syms.getD nm 0) % (2 ^ 32 : Nat)).toNat))
  for (nm, (shn, al, sz)) in st.commons.toList do
    defn := defn.insert nm (shn, al); size := size.insert nm sz
  let alignSyms := st.order.filter alignPad.contains
  let isGlobal (s : String) : Bool :=
    st.globals.contains s || st.commons.contains s || !defn.contains s
  let tls : List Nat := ordered.toList.filterMap fun (nm, _) =>
    if (st.attrs.getD nm {}).flags &&& 0x400 != 0 then idx.get? nm else none
  let typeOf (s : String) : Nat :=
    if st.commons.contains s then 1
    -- a label in a TLS section is a TLS symbol
    else if (defn.get? s).any (fun (k, _) => tls.contains k) then 6
    else st.types.getD s 0
  -- the other sections' symbols stand among the local ones, where each was first named
  let own : Std.HashMap String Nat := Std.HashMap.ofList
    ((ordered.toList.filter (!pre.contains ·.1)).map fun (nm, _) => (sectionSym nm, idx.getD nm 0))
  let isSection (s : String) : Bool := s.startsWith "section "
  let locals := st.order.filter fun s => if isSection s then own.contains s else !isGlobal s
  let globals := st.order.filter fun s => !isSection s && isGlobal s
  -- .mw_info records reference symbol indices; build the symbol list first
  let execSec (k : Nat) : Bool := ordered.any fun (nm, _) =>
    idx.getD nm 0 == k && (st.attrs.getD nm {}).flags &&& flagX != 0
  let recordFor (s : String) : Option (List UInt8) :=
    if let some (_, al, _) := st.commons.get? s then some [0, al.log2.toUInt8, 1]
    else if isSection s then none
    else if typeOf s == 2 || (isGlobal s && (defn.get? s |>.any (execSec ·.1))) then some [0, 0xff, 3]
    else if typeOf s == 1 then some [0, 0xff, 1]   -- `@object`, local or global
    else none
  let hasMw := !alignSyms.isEmpty || st.order.any (recordFor · |>.isSome)
  let mwIdx := n
  -- symbol order
  let mut syms : Array (Option String × Nat) := #[(none, 0)]    -- (name, section index for section symbols)
  for (nm, _) in ordered do
    if pre.contains nm then syms := syms.push (none, idx.getD nm 0)
  for s in locals do
    syms := syms.push (match own.get? s with | some k => (none, k) | none => (some s, 0))
  for (nm, _) in ordered do
    if !pre.contains nm && !st.order.contains (sectionSym nm) then syms := syms.push (none, idx.getD nm 0)
  if hasMw then syms := syms.push (none, mwIdx)
  let firstGlobal := syms.size
  for s in globals do syms := syms.push (some s, 0)
  let symIdx : Std.HashMap String Nat := Id.run do
    let mut m := {}
    for (e, k) in syms.zipIdx do
      if let (some s, _) := e then m := m.insert s k
    return m
  let (strBytes, strOff) := strtab (syms.filterMap (·.1)) (share := false)
  let mut symBytes : List UInt8 := []
  for (e, sec) in syms do
    match e with
    | none => symBytes := symBytes ++ sym 0 (if sec == 0 then 0 else 3) 0 0 0 sec
    | some s =>
      let (shn, v) := defn.getD s (0, 0)
      symBytes := symBytes ++ sym (strOff.getD s 0) (typeOf s) (if isGlobal s then 1 else 0) v
        (size.getD s 0) shn
  -- .mw_info
  let mut mw : List UInt8 := []
  for s in alignSyms do
    mw := mw ++ u32 13 ++ [3] ++ u32 (symIdx.getD s 0) ++ u32 (alignPad.getD s 0)
  for s in st.order do
    if let some r := recordFor s then
      mw := mw ++ u32 (4 + r.length + 4) ++ r ++ u32 (symIdx.getD s 0)
  -- section headers
  let symtabIdx := n + (if hasMw then 1 else 0) + 1
  let mut sh : Array Shdr := #[{ name := "", type := 0, align := 0 }]
  for (name, o) in ordered do
    let a := st.attrs.getD name {}
    sh := sh.push { name, type := a.type, flags := a.flags, data := o.bytes,
                    align := secAlign a (itemsOf name), entsize := a.entsize }
    if !o.relocs.isEmpty then
      let mut rb : List UInt8 := []
      for r in o.relocs do
        -- "" = symbol 0: the constant and operator entries of an expression relocation
        let some si := (if r.sym == "" then some 0 else symIdx.get? r.sym)
          | throw s!"relocation against unknown symbol {r.sym}"
        rb := rb ++ u32 r.offset ++ u32 (si * 256 + r.type) ++ i32 r.addend
      sh := sh.push { name := ".rela" ++ name, type := 4, data := ⟨rb.toArray⟩, link := symtabIdx,
                      info := idx.getD name 0, align := 4, entsize := 12 }
  if hasMw then sh := sh.push { name := ".mw_info", type := 0x70000003, data := ⟨mw.toArray⟩ }
  let shstrIdx := sh.size
  let names := #[".symtab", ".strtab", ".shstrtab"] ++ sh.map (·.name)
  let (shstr, shOff) := strtab names
  sh := sh.push { name := ".shstrtab", type := 3, data := shstr }
  sh := sh.push { name := ".symtab", type := 2, data := ⟨symBytes.toArray⟩, link := symtabIdx + 1,
                  info := firstGlobal, align := 4, entsize := 16 }
  sh := sh.push { name := ".strtab", type := 3, data := strBytes }
  -- file layout
  let a4 (x : Nat) := (x + 3) / 4 * 4
  let late (h : Shdr) := h.type == 2 || h.name == ".strtab" || h.type == 4
  let mut off : Array Nat := Array.replicate sh.size 0
  let mut cur := 52
  for (h, k) in sh.zipIdx do
    -- NOBITS (`.bss` and the like): an offset, no file bytes
    if k != 0 && !late h then off := off.set! k cur; cur := cur + (if h.type == 8 then 0 else h.data.size)
  let shoff := a4 cur
  cur := shoff + 40 * sh.size
  for (h, k) in sh.zipIdx do
    if h.type == 2 || h.name == ".strtab" then off := off.set! k cur; cur := cur + h.data.size
  for (h, k) in sh.zipIdx do
    if h.type == 4 then cur := a4 cur; off := off.set! k cur; cur := cur + h.data.size
  let mut out : Array UInt8 := Array.replicate cur 0
  let ident : List UInt8 := [0x7f, 0x45, 0x4c, 0x46, 1, 1, 1] ++ List.replicate 9 0
  let hdr := ident ++ u16 1 ++ u16 0x40c8 ++ u32 1 ++ u32 0 ++ u32 0 ++ u32 shoff ++ u32 0x402 ++
    u16 52 ++ u16 0 ++ u16 0 ++ u16 40 ++ u16 sh.size ++ u16 shstrIdx
  let put (out : Array UInt8) (at_ : Nat) (bs : List UInt8) : Array UInt8 := Id.run do
    let mut o := out
    for (b, k) in bs.zipIdx do o := o.set! (at_ + k) b
    return o
  out := put out 0 hdr
  for (h, k) in sh.zipIdx do
    if k != 0 && h.type != 8 then out := put out off[k]! h.data.toList
    let shb := if k == 0 then List.replicate 40 0 else
      u32 (shOff.getD h.name 0) ++ u32 h.type ++ u32 h.flags ++ u32 0 ++ u32 off[k]! ++
      u32 h.data.size ++ u32 h.link ++ u32 h.info ++ u32 h.align ++ u32 h.entsize
    out := put out (shoff + 40 * k) shb
  return ⟨out⟩

/-- Assemble preprocessed source text into an object file; also the statements not understood. -/
def assembleObject (text : String) : Except String (ByteArray × Array (Nat × String)) := do
  let (st, secs) ← assembleFull text
  return (← object st secs, st.unsupported)

end Vspa.Encode.Elf
