# VSPA2 instruction encoding (learned) and our assembler (toolchain layer T1)

This page records what we learned about the VSPA2 instruction encoding by observing NXP's
assembler, and how it is turned into our own target description, encoder/decoder and assembler.
The encoding is not taken from the ISA manual, only most operand names are (§7): every rule below was measured (probe → bytes) and is
re-checked by the scripts named in each section. Evidence tier of all of it: *toolchain
observation* (what vspa2-as of the 14.00 beta toolchain writes, options `-mvcpu -core_type=sp
-mau16`).

## 0. Status

| What | Result |
|---|---|
| Python discovery assembler `encoding/asm.py` vs vspa2-as, corpus (the 121 public kernels, the timing probe and our 4 files of example lines, preprocessed) | **126/126 files byte-identical**, all sections incl. IPPU `.itext` |
| Lean assembler `vspa-as` (`VspaModel/Encode/`) vs vspa2-as, same corpus, section bytes | **126/126 files byte-identical**, 22042/22042 words |
| Lean `vspa-as -o x.o` vs vspa2-as's object (`check_elf.py`) | **126/126 `.o` files byte-identical** (header, sections, symbols, 1532 relocations, `.mw_info`, string tables, layout) |
| Learned VCPU forms vs single-op probes (`check_probes.py`) | 97353/97353 accepted probes encoded exactly; 0 false accepts on 80838 rejected probes |
| Learned IPPU forms (`ippu.py check`) | 4990/4990 exact, 0 false accepts on 27244 rejects, 230/230 corpus bundles |
| Lean target description | 414 encodings (`Record`), 376 canonical, 488 spellings (`AsmForm`) |
| Lean proofs | `decode_sound`, `decode_complete`, `decode_encode` (canonical records), no `sorry` |

Coverage is the instruction *shapes the corpus uses* (464 VCPU forms, 24 IPPU
forms), each swept over all its registers, keywords and immediate bit patterns — not yet the whole
ISA. A shape outside the corpus is learned by adding one example line and rerunning `learn.py`.

## 1. VCPU word layout

A VCPU instruction word is 64 bits (little-endian in `.text`). Bits 63..61 select the format;
each format carries a fixed set of *families* (opcode slots) at fixed bit ranges:

| Format | bits 63..61 | slots (bit ranges) |
|---|---|---|
| F1 | `011` | X [60], B [59:43], A [42:24], V [23:2], Z [1:0] |
| F2 | `010` | X [60], C [59:24], V [23:2], Z [1:0] |
| F3 | `001` | X [60], S [59:31], V [23:2], Z [1:0] |
| F4 | `000` | X [60], D [59:2], Z [1:0] |
| HW | `1xx` | S-high [59:31], S-low [30:2], Z [1:0] — two scalar ops in one word |

Family widths: A 19, B 17, C 36, S 29, D 58, V 22, Z 2, X 1 bits. An op is encoded as a
*family-local code* that is shifted into its slot. Many mnemonics have codes in several families
(e.g. `mv a1, a2` in B and in S; `ld` in S, C, A); the assembler chooses (§4).

V holds the AU (vector) ops (`rmad`, `ld.normal R6`, `rd S0` …), Z the loop/return markers
(`rts`, `loop_begin`), A/B/C/D/S the VCPU ops.

## 2. Operand fields

Within a family-local code an op has *opcode bits* plus one field per written operand:

* **Register / keyword fields**: a table name → bits. Registers `g0`–`g11`, `a0`–`a19`, `sp`,
  `R0`–`R7`, `rS0 rS1 rS2 rV rSt`, `S0`–`S2`; keywords as written (case-insensitive).
  Fields may be 4, 5 or 6 bits wide; `sp` is often the all-ones code of a 6-bit field.
* **`sp` and other odd registers**: when one register alone flips a bit that is constant for all
  others, it selects another encoding (e.g. `ld g4, [sp+N]` has a 10-bit offset, `[aN+N]` a 9-bit
  one; `mv sp, a1` changes the sub-opcode). Such a value gets its own form, swept around it.
* **Register-class combinations**: some spellings accept only certain class combinations
  (`mvS` needs an a-register on one side; g,g is another instruction). Each form lists the
  combinations it was seen accepting.
* **Register lists** (`pushm`/`popm`/`ldm`/`stm`): one bit per register, order-free, no
  duplicates.
* **Register groups** (pairs `mv.d [rV], g4:g5`, quads `mv.q`/`fill.q [rV], g4:g5:g6:g7`): all
  members land in the same field. vspa2-as takes only consecutive registers (pairs g0:g1 … g10:g11,
  quads g0 … g8 as base); `learn.py` varies a group as a whole, and `vspa-as` (`matchForm`) rejects a
  group whose members give different field values (`g0:g2:g4:g6`, `g3:g7`). Quads based on g8 have a
  record of their own.
* **Immediates**: value bit *i* → code bit `pos[i]` (two's complement within the field width),
  with a legal range and:
  * `step`: scaled immediates, the low `step` bits must be zero and are not stored;
  * `offset`: counts stored minus one (`u = v/2^step − offset`, e.g. `set.xtrm …, N` for
    N = 64…2048 stores N/32 − 1);
  * `log2`: sizes stored as their logarithm (only powers of two are legal);
  * split fields: one operand with two encodings told apart by a mode bit
    (`set.xtrm` N ≤ 32 as log2, N ≥ 64 as above).
* **Symbols** (labels, externals): vspa2-as never resolves them in the object; the field is 0 and a
  relocation is emitted (§7a). An operand that is a symbol takes the widest form of the op. Exception:
  `set.loop N, START, END` with two local labels is resolved to the body length
  `(END − START)/8 + 1`.
* vspa2-as silently wraps numbers outside [−2^31, 2^32); those are not part of the description.

## 3. Assembler syntax facts

* Operands are lexed into registers, numbers, symbols, keywords and punctuation; constant
  expressions (`5*(16*4)+2`, `.set` symbols) fold into one number; a `+`/`-` right after a
  register or `]` is the number's sign (`[a1]+32`, `[a7]-31`).
* An unknown identifier in an operand position is a symbol, not an error.
* Optional keyword operands are positional (`set.Smode S0chs, S0straight, S1real1` is accepted,
  `set.Smode S0straight, S0chs, S1real1` is not); fewer keywords = defaults for the rest.

## 4. Bundles, families and packing (assembler policy, observed)

* **Family choice**: candidates per op are ordered by (relocated operand: widest field first),
  family preference **B, A, S, C, D, V, Z, X**, smaller immediate range, fewer table entries; the
  first combination in which the non-V/Z/X families are distinct and fit one format wins.
* **Format choice**: a single S op (no V) → HW; else the first of F1–F4 whose slots contain all
  families (F1 only for A/B cores, or for a bundle of only V/Z/X ops).
* **`nop`** is dropped from a bundle; an all-`nop` bundle is a lone S `nop` (HW candidate);
  `nop; loop_end` and similar bundles of markers only are an empty F1 word.
* **Leading `fnop`**: the bundle keeps only its Z/X ops; vector ops after it are dropped.
* **What doesn't go together** is an error in `vspa-as` since 2026-12-25 (`VspaModel/Pack/Legal.lean`): before, `mv a2, 5; fnop` lost its `fnop`,
  `fnop; mv a2, 5` its `mv`, and two ops with one V sub-field were or-ed. vspa2-as refuses these too. It takes three kinds that `vspa-as` refuses:
  `fnop` before a V op, which it drops without a word (`fnop; wr.fftn`), `swbreak` twice, and `ld Rn` beside `clr` or another `ld.*` (`clr R0; ld R0`).
  NXP's assembler has a word for the last kind (we haven't asked a chip whether it runs), and this version refuses it because our table lacks the second encoding of `ld Rn`, outside the V slot: 23 of the pairs tried,
  `ld Rn` beside `clr Rn` or another `ld.*`, in either order. Written on two lines they assemble.
* **Pseudo ops**: VCPU `loop_end` has no bits (its encoding is all zero in V).
* **HW pairing**: two consecutive bundles that each consist of one op with an S encoding share
  one HW word (first in the low half), **unless** the second carries a label; either contains a
  Z/X op (`rts`, `loop_begin`, `loop_end`, `swbreak`, `break`, `fnop`); either is in one of the
  two delay slots after a branch (`jmp`, `jsr`, `rts`, `loop_break`, `swi`); either is inside a
  hardware loop (`loop_begin` … `loop_end`); data lies between them; or **any directive statement**
  (`.set`, `.if`, `.else`, `.endif`, `.rept`, `.macro` definition, `.global`, `.align`, …, but not
  `.endr`/`.endm`) or a cpp line marker (`# N "file"`) lies between them.

## 5. IPPU

IPPU code sits between `.ippu` and `.vcpu`, normally in section `.itext`. Every IPPU bundle is one
**32-bit** little-endian word, the OR of its ops' codes. Registers: `a0 a1`, `as0`–`as3`,
`m0 m1`, `r0 r1`, `mem_elem_rd_ptr mem_elem_wr_ptr r_rd_ptr r_wr_ptr` (`as4` and up are symbols,
`a2`/`m2`/`r2` are rejected). `loop_begin N` sets bits in its own word; **`loop_end N` is only
accepted after a `loop_begin N`, and its bits are ORed into the previous IPPU word** (so
`loop_begin 0; loop_end 0;` in one bundle marks the bundle before it).

## 6. The Lean target description (LLVM-style)

Model: LLVM's MC layer for Hexagon (a VLIW DSP). One description, everything else derived:

| LLVM | here |
|---|---|
| `.td` instruction records (`Inst{…}` bits) | `Target.Record`: family, opcode bits, fields as bit-position lists, flags (`isBranch`, `mayLoad`, `mayStore`, unit, `marksPrevious`) |
| AsmString / InstAlias / AsmMatcher | `Target.AsmForm`: mnemonic, operand skeleton, class signature, per-operand mapping (table, register list, immediate transform and range), class combinations, candidate ordering keys |
| MCInst | `Encode.Insn`: record index + one raw value per field |
| MCCodeEmitter / MCDisassembler | `Encode.encode` / `Encode.decode` |
| packetizer rules | `Target.Format.families`, `familyPriority`, packing rules in `Encode/Asm.lean` |

Files:

* `VspaModel/Target/Types.lean` — the types and the bundle-format data.
* `VspaModel/Target/Data.lean` — **generated** by `encoding/gen_lean.py` from
  `encoding/vspa2_insns.json` + `encoding/ippu_insns.json`: 361 records, 431 spellings, register
  classes, keyword lists. Forms with the same family, opcode bits and field positions share one
  record (e.g. `add`/`addS` spellings of one encoding).
* `VspaModel/Encode/Bits.lean` — `scatter`/`gather` of a field and `gather_scatter_or`.
* `VspaModel/Encode/Record.lean` — encoder, decoder and the theorems for any well-formed list of records.
* `VspaModel/Encode/RecordTable.lean` — the theorems for our description. Checking it takes up to 4 GB of memory, so the assembler does not import this module:
  `lake build vspa-as` alone does **not** check these theorems. `lake build VspaModel.Encode.RecordTable` does. The module also fixes the axioms they use:
  * `decode_sound : decode fam w = some i → encode i = some (fam, w)`;
  * `decode_complete`: every encodable instruction decodes to an instruction with the same code;
  * `decode_encode : i.enc ∈ canonicalRecords → encode i = some (fam, w) → decode fam w = some i`.
  A record is *canonical* when every earlier record of its family is provably disjoint from it
  (`disjointB`: an opcode bit differs, or a register/keyword field lies on the other's opcode bits
  with an illegal value there). 336 of 361 are; the other 25 are aliases (e.g. `and d, #imm` is
  `and d, d, #imm`, `set.Smode` with fewer keywords), which decode to their canonical twin with the
  same code. Well-formedness and canonicity of the generated table are decided by the kernel
  (`decide +kernel`, ~30 s).
* `VspaModel/Encode/Lex.lean`, `Asm.lean`, `Main.lean` — `lake build vspa-as`: the assembler
  (gas-like front end, candidate matching from the description, family/format choice, HW pairing,
  IPPU). Input: preprocessed source (`.sl`), or a self-contained `.sx` (own cpp, no `#include`).
  Output: section bytes (`<name> <size> <hex>` per line, or `-o FILE --section NAME` raw).

## 7. Tools (encoding/)

Python is used only for discovery and comparison.

| Script | Role |
|---|---|
| `nxp.py`, `probe.py` | run vspa2-as on probe bundles; cache in `work/` (git-ignored) |
| `corpus.py`, `inventory.py` | preprocess the kernels to learn from into `work/corpus/*.sl`; list their micro-ops |
| `learn.py` | sweep every corpus op shape over registers, keywords, immediate bit patterns; re-sweep around odd values and corpus ops no form covers (half an hour with an empty cache, 5 min with a full one) |
| `analyze.py` | derive the forms (fields by GF(2)-affine fit, ranges, steps, register exceptions, register lists, class combinations) → `vspa2_insns.json` |
| `ippu.py learn/check` | the same for the IPPU → `ippu_insns.json` |
| `asm.py`, `encode.py`, `lex.py` | discovery assembler |
| `check_probes.py`, `check_corpus.py` | Python forms/assembler vs vspa2-as |
| `gen_lean.py` | JSON → `VspaModel/Target/Data.lean` |
| `gen_td.py` | JSON → TableGen records for the LLVM backend (`llvm-vspa`) |
| `check_lean.py` | Lean `vspa-as` vs vspa2-as on the corpus (section bytes) |
| `check_elf.py`, `elfdump.py` | Lean `vspa-as -o` objects vs vspa2-as's, whole file; a small ELF32 reader |

**What the tables come from.** Only from what vspa2-as of the 14.00 toolchain puts out: `learn.py` gives it an
operation with changed operands and keeps the word it writes or the fact that it refuses, `analyze.py`
derives the fields from these words. vspa2-as is a GNU assembler with NXP's changes (so NXP's list of
the software in the toolchain); its source was not consulted, and no part of the toolchain was
disassembled for the tables. No other tool of NXP takes part:

* Which family an operation is in follows from the word's format; in F1, whose A, B and V slots stand side
  by side, from the slot that is not zero, or from the other operands of the same sweep. `nop`,
  `fnop` and `loop_end` have no code bits at all and count as V.
* Where one spelling has several layouts (short and scaled offsets, signed and unsigned numbers, g and a
  registers), `analyze.py` finds the code bit that tells them apart by trying (`mode_bits`).
* The first version of the tables (until 2026-12-23) asked NXP's disassembler `vspa-ds` for both and for the
  names of the operations. The present tables were learned again without it. On all 459273 single
  operations asked so far the old and the new table accept the same and give the same words, and a run with an
  empty probe cache gives the committed tables. (28 forms were added after that comparison; the others did not change.)
* The kernels are preprocessed by the host's `cpp`.

The operations to start from are those of two published kernel collections
(`tests/timing/corpus/wifi` and `vspa-lib`), and of our
own timing probe and example lines in `encoding/forms/*.sx`; add a line there for a new form and regenerate. No
other kernel is needed. `corpus.py --with DIR` adds local kernels for wider checks of the assembler; do not
learn from them. Two word lists are inputs:

* `enums.json`: the names an operand can take (`S0mode`, `ror`, …), so that a sweep tries all of
  them and not only those the kernels use. Most are transcribed from the operand lists in the
  instruction overview of NXP's VSPA-16SP instruction set manual (ISA v2.0,
  [published](https://github.com/nxp-agentic-ai/vspa-agent-skills) under NXP's own licence). The groups `Rmode`,
  `Vmode` and `xtrm_*` were put together by hand, at first partly from `vspa-ds` output; every name in them
  is in the manual (checked 2026-12-23). The `S1` names without underscore are spellings
  vspa2-as takes too.
* `keywords.txt`: the words that can be an operand of their own. Where no spelling of an operation takes
  such a word, or `S0`, `S1`, `S2`, vspa2-as reads it as a label (`set.loop g9, S1, E1`, `jmp max`), and so
  does `vspa-as`; only the S modes, the precisions, the nco registers and `H` are reserved (`check_directives.py`
  has the cases). The list holds all names of `enums.json`, and
  `H`, `radix2`, `S0chs`, `S0conj`. The first version had also swept up 119 words that no
  operand has (`temp`, `order`, `i`, …), and a label of such a name did not assemble. Each of them was
  given to vspa2-as in `mv`, `jmp` and `add` (2026-12-23): it takes them as symbols (`r1` and `r2` as
  registers, which the lexer knows).

`forms/backend_forms.sx` holds the backend's forms; `forms/ip_forms.sx` the 3-operand indirect
`mvip` spellings and `swbreak` (the llvm backend needs them; the only corpus kernel with the
`mvip` forms has them in a part its build does not select). `forms/vra_forms.sx`: the VRA readers
`mv.w`/`mv.h gX, [rS0]`, all `st.high`/`st.low` spellings and `xtrm` into a, g or both. `forms/more_forms.sx`: forms that the two
collections do not use, among them the scalar loads and stores without offset or step (`ld g1, [a0]`). A one-register
list without an offset (`ldm g1, [sp]`) is not learned.
`corpus.py` needs the kernels' headers: `VSPA_SRC_ROOT`, the directory with checkouts of
`la9310-wifi` and `la931x_vspa_common`, or `--headers DIR`. Without them many kernels keep
unexpanded macros, and `learn.py` would sweep those as if they were symbols.

A field's range is the range of values the sweep saw accepted, not the range its bit width
allows. So the sweep's value list (`learn.py` `NUMS`) has to reach each field's ends. The scaled
address fields (`*.laddr`, 9 bits × 64) once stopped at 253·64. Our encoder then fell back to the
wide C form for 254·64 and 255·64, while vspa2-as kept the short form. A comparison of single ops found this.

The scripts that run the Lean executables (`check_lean`, `check_elf`,
`check_directives`) take them through `encoding/lakebin.py`: `lake build <exe>`, then a private copy for
the run. A concurrent relink by another build in the same tree therefore cannot remove or swap
the binary under them.

Regenerate: `VSPA_SRC_ROOT=… python3 -I encoding/corpus.py && python3 -I encoding/learn.py && python3 -I encoding/analyze.py &&
python3 -I encoding/ippu.py learn && python3 -I encoding/gen_lean.py && lake build vspa-as &&
python3 -I encoding/check_lean.py && python3 -I encoding/check_elf.py`.

## 7a. The object file (`vspa-as -o x.o`, `VspaModel/Encode/Elf.lean`)

Observed on the corpus objects and on small probe sources; `check_elf.py` compares whole files.

* **Header**: ELF32 little-endian, `ET_REL`, machine 0x40c8, version 1, flags 0x402, no program
  headers.
* **Sections**: `.text`, `.data`, `.bss` first (when not empty), then other sections in order of
  appearance (`.itext`); each followed by its `.rela.<name>` when it has relocations; then
  `.mw_info` (only when it has records), `.shstrtab`, `.symtab`, `.strtab`.
  `.rela.*`: RELA, entry 12, align 4, link `.symtab`. `.mw_info`: type 0x70000003, align 1.
* **Section attributes** (measured 2026-12-23, `check_directives.py` `SECTIONS`), fixed when a
  section is first named. The letters `a w x M S` give the flags A, W, X, M, S; M counts only with an entry
  size. `@progbits`, `@nobits`, `@note` give the type. Known names have attributes of their own:

  | names | type | flags |
  |---|---|---|
  | `.text`, `.text.*`, `.init`, `.fini` | PROGBITS | AX |
  | `.data`, `.data.*`, `.data1`, `.sdata`, `.sdata.*`, `.got` | PROGBITS | WA |
  | `.rodata`, `.rodata.*`, `.rodata1`, `.sdata2`, `.sdata2.*`, `.sbss2`, `.sbss2.*` | PROGBITS | A |
  | `.bss`, `.bss.*`, `.sbss`, `.sbss.*`, `.gnu.linkonce.b*` | NOBITS | WA |
  | `.tdata`, `.tdata.*` / `.tbss`, `.tbss.*` | PROGBITS / NOBITS | WA, TLS |
  | `.init_array` / `.fini_array` / `.preinit_array` | 14 / 15 / 16 | WA |
  | `.plt` | NOBITS | AX |
  | `.note*` (`.note.GNU-stack`: PROGBITS) | NOTE | none |
  | every other name (`.text_x`, `.data1.a`, `.comment`, …) | PROGBITS | none |

  Letters that a known name has anyway change nothing (`.data.k,"a"` stays WA). If one letter goes
  beyond its flags, the section gets exactly the letters given, with a warning (`.rodata.z,"aw"` is WA,
  `.text.z,"aw"` loses X). A later `.section` of the same name with other flags or another type
  changes nothing, with a warning; `.text`, `.data` and `.bss` exist from the start. vspa-as refuses
  what it does not model (the letters `e`, `G`, `T`, other types).
* **Alignment** of a section: its largest `.align`, at least 8 with flag X, 4 for IPPU code, else 1.
  `.align n` counts 16-bit words (2n bytes) in every section, code too; `.balign n` and `.p2align n`
  count bytes.
* **IPPU code**: `.ippu` goes to `.itext` and gives it the flags AX plus 0x20000000, `.vcpu` goes to
  `.text`. An executable section that `.section` names in between becomes IPPU code as well.
* **Which sections are written**: those with a label, an `.align`, an operation or data. `.space`
  (`.zero`, `.skip`) alone writes none, not even NOBITS. NOBITS sections have a size, no file bytes.
* **File layout**: header, the contents of every section except symbol table, string table and
  relocations back to back (no padding), section headers at the next multiple of 4, `.symtab`,
  `.strtab`, then each relocation section at the next multiple of 4.
* **String tables**: `.shstrtab` = `.symtab .strtab .shstrtab`, then the section names in order,
  a name that is the tail of another one stored only inside it (`.text` in `.rela.text`).
  `.strtab` holds every symbol name once, in symbol order, without tail sharing.
* **Symbols**: null; section symbols of `.text/.data/.bss`; local symbols in *creation order* (first
  mention anywhere: label, operand, `.global`, `.type`, `.size`, `.set`), among them the section
  symbols of the other sections, where each is first named; that of an `.itext` which `.ippu` created;
  that of `.mw_info`; then the global symbols in creation order. Local: labels,
  `.set`/`.equ` names (absolute, `SHN_ABS`, final value) and one `__align_N` per `.align`
  (address before the padding). Global: `.global` names, `.icomm`/`.comm` symbols, and every name
  used but not defined (undefined, NOTYPE). `.extern` creates nothing. Values are byte addresses;
  `.type` gives FUNC/OBJECT; `.size` is evaluated at its location (`. - f` or `end - f`).
  `.icomm name, n` / `.comm`: OBJECT, section 0xff01 / `SHN_COMMON`, value = alignment = the
  smallest power of two ≥ n, at most 16.
* **`.mw_info`** records (`u32` total length, payload, symbol index): first one per `.align`
  (`03`, symbol, padding bytes: 13 bytes), then per symbol in creation order: functions and global
  symbols defined in a section with flag X (`00 ff 03`), common symbols (`00`, log2 alignment, `01`), `@object`
  symbols, local or global (`00 ff 01`).
* **Relocations** (RELA, offset = byte address of the 64-bit word or 32-bit IPPU word, sorted by
  offset, higher field first inside a word). The type is fixed by the patched field; the addend is
  the symbol offset written in the source times a scale:

  | type | field (bit range in the word) | example | addend scale |
  |---|---|---|---|
  | 4 | S, low HW half (bits 6..24) | `ld g1, _x+5` alone, `st _x, g1` | 2 |
  | 5 | S, high HW half or F3 (bits 35..53) | second op of an HW pair | 2 |
  | 8 | C, 25-bit target (bits 24..48) | `jmp L`, `jsr _f` | 4 |
  | 9 | D, 19-bit address beside a 32-bit immediate (bits 34..52) | `st _x+2*k, 0x5753` | 2 |
  | 11 | D, 32-bit immediate (bits 2..33) | `mv g4, label` | 2 |
  | 13 | C, 19-bit field (bits 24..42) | `mv a3, _buf` | 2 |
  | 16 | IPPU, 16-bit target (bits 4..19) | `jsr L` in `.itext` | 4 |
  | 12 | data, 32 bits (`.word`/`.long`/`.4byte`) | `.word _a + 4` | 2 |
  | 3 | data, 32 bits in a section without flag A | `.word _a + 4` | 1 |
  | 2 | data, 16 bits (`.short`/`.2byte`) | `.short _a` | 1 |
  | 1 | data, 8 bits (`.byte`) | `.byte _a` | 1 |

  Data relocations are against the named symbol (local or global, not the section symbol); the
  field holds 0. `.space`/`.zero`/`.skip n[, fill]` and `.ascii`/`.asciz`/`.string` are data
  bytes. `encoding/check_directives.py` compares such sources with vspa2-as (the corpus has
  none; the Python twin `asm.py` does not have them).

* The constant beside a symbol must fit the field, signed or unsigned: −2^(8n) ≤ c < 2^(8n) in assembler
  units, with n = 3 bytes for the 19-bit fields, 4 for the 32-bit ones and `jmp`/`jsr`, 2 for the IPPU's
  `jsr`, and the size of a data field. vspa2-as refuses the others, and so does `vspa-as` since 2026-12-23;
  before, `ld g0, _s+4294967300` gave the relocation of `_s+4`.
* A data constant that does not fit is cut to the field with a warning, as vspa2-as does it (`.byte 300` is
  0x2c). It fits if its upper bits, of 64, are a zero or sign extension: −128 to 255 for `.byte`.
* **Expression relocations** (measured 2026-12-21 with vspa2-as and vspa2-ld). A data word whose
  expression is more than `sym ± c` (`.word _x*2`, `_x<<1`, `_x - _y`, `(_x + 3)*2`) becomes a
  small stack program, every entry at the offset of the field, in this order:

  | type | meaning | symbol / addend |
  |---|---|---|
  | 0xfd | push | a symbol (its index) or a constant (symbol 0, addend = the value) |
  | 0xfe | operator | addend = code: 2 `~` (unary), 4 `*`, 5 `/`, 6 `%`, 7 `+`, 8 `-`, 0xb `<<`, 0xc `>>`, 0x13 `&`, 0x14 `\|`, 0x15 `^` |
  | 0xff | store | addend = the field's type: 12 `.word` (3 in a section without flag A), 2 `.short`, 1 `.byte` |

  The program is the post-order of the expression (`2*_x`: push 2, push `_x`, 4). Additive
  constants are scaled like the addend of a plain relocation: ×2 in `.word` (type 12), as written
  in `.short`/`.byte` (`.word _x*2 + 1`: push 2, op 7; `.short _x*2 + 1`: push 1, op 7). Every other
  constant (`*2`, `<<1`, `&3`) is written as is.

  vspa2-as builds the expression the GAS way, and the program follows from that. An operator node
  carries its own additive constant, and constants added anywhere at its level gather there
  (`_x*2 + 5 - 1`: one push 8, op 7; `1 + _x*2` gives the same). `sym + c` inside a larger
  expression is push sym, push c, op 7. `sym1 + c1 + sym2 + c2` is push sym1, push sym2, op 7,
  then the sum of the constants. A top-level `-sym + c` is push c, push sym, op 8 (`-_x` = 0 −
  `_x`). Nested, `-sym` is push sym, op 1 (`-_x*2`). `~e` is e, op 2. vspa2-as rejects a
  relocated right operand of `-` other than a plain symbol (`_a*2 - (_b+1)`, `_b*2 - _a*2`,
  `3 - _a*2`) and unary minus of anything but a symbol (`-(_a*2)`). The constant of a
  difference goes into the addend of the minuend's push (`_a - _b + 3`: push `_a` + 6, push
  `_b`, op 8), and vspa2-ld adds push addends, so `_a - _b + 3` links right. With a non-symbol
  minuend (`_a*2 - _b + 3`) the addend lands on the push of `_b` instead, and the linked value
  is `_a*2 - _b - 3`: vspa2-as gets the sign wrong without a message (linked, 2026-12-21).
  `*1`, `*0` and `<<0` are kept, not folded.

  vspa-as implements exactly these shapes. Each of them is compared byte for byte with vspa2-as
  in `encoding/check_directives.py`, together with a linked image of `.word _x*2 + b` and
  friends. It refuses with an error what vspa2-as rejects, the wrong-sign `<expr> - sym + c`, and
  any mix at one parenthesis level of operators that GAS and C rank differently. GAS ranks `<<`,
  `>>` with `*` and `& | ^` above `+`. So `_a + 1 << 1` needs parentheses; `+ - * / %` mix freely.

  vspa2-ld evaluates the program with every symbol at its ELF address (bytes) plus its push
  addend, and the store divides by 2 as an unsigned shift: a negative result links to
  0x7fff…  (`_x - _y` with `_y` 16 bytes above `_x` gives 0x7ffffff8, not −8). So `.word _x` links to the half-word address of `_x`, and **`.word _x*2` (or `_x<<1`,
  `2*_x`, `_x+_x`) links to its byte address**; `.word _x*2 + b` is byte b of `_x`. Linked values
  with `_x` at ELF address 0x488: `_x` 0x244, `_x*2` 0x488, `_x*2+1` 0x489, `_x+3` 0x247,
  `(_x+3)*2` 0x48e, `_x>>1` 0x122; with `_y` = `_x` + 16 bytes, `_y - _x` 8, `_y - _x + 3` 11.
  VSPA3 (it3a-as; reported, not checked here) writes `.word` constants halved (byte addends);
  `.short`/`.byte` are the same. fsvspacc itself emits only type 12 (`char *p = &buf[3]`:
  `_buf + 6`): C pointers are half-word addresses.

## 8. Open items

* Object output covers the corpus directives. Not implemented:
  `.previous`, `.pushsection`, section groups, and the compiler's assembly dialect (labels without
  colon, `.symbol_align`, `.stack_effect`, `#` comments after operands): C units are still assembled by fsvspacc.
* Coverage beyond the corpus shapes (whole-ISA sweep of the mnemonic list).
* Legality is "what vspa2-as accepts"; cross-operand rules that the corpus never exercises with
  two changed operands are only covered by the class combinations seen.
* `isBranch`/`mayLoad`/`mayStore` and the execution unit are derived from mnemonics and families
  (assumed, not measured).
* Lean proofs cover the record level (family-local codes); the word level (formats, HW pairs) and
  the assembler front end are tested (byte-identical corpus), not proved.
