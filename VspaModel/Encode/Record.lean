/-
Encoder and decoder of the target description's instructions (LLVM: MCCodeEmitter and
MCDisassembler), on family-local codes, with their correctness:

* `decodeIn_sound`: whatever the decoder returns re-encodes to the decoded code;
* `decodeIn_complete`: every encodable instruction is decoded (to itself or to an alias with the
  same code);
* `decodeIn_encode`: an instruction of a *canonical* record decodes to itself,
  `decode (encode i) = some i`.

The theorems are stated for any record list that is well-formed (`wfB`) and are instantiated for
the generated description `Target.records` at the end, where the side conditions are decided.
-/
import VspaModel.Target.Data
import VspaModel.Encode.Bits

namespace Vspa.Encode

open Vspa.Target

set_option maxRecDepth 100000

/-- An instruction (LLVM: MCInst): an encoding (index into the record list) and one raw value per
field of that encoding. -/
structure Insn where
  enc : Nat
  vals : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def encodeFields : List Field → List Nat → Nat
  | f :: fs, v :: vs => scatter f.pos v ||| encodeFields fs vs
  | _, _ => 0

/-- The family-local code of a record with field values `vals`. -/
def _root_.Vspa.Target.Record.code (r : Record) (vals : List Nat) : Nat := r.fixed ||| encodeFields r.fields vals

/-- A field value fits the field and, for register/keyword fields, is one of the listed codes. -/
def fieldOk (f : Field) (v : Nat) : Bool :=
  decide (v < 2 ^ f.pos.length) && (match f.allowed with | none => true | some l => l.contains v)

def valsOk : List Field → List Nat → Bool
  | [], [] => true
  | f :: fs, v :: vs => fieldOk f v && valsOk fs vs
  | _, _ => false

/-- Decode `w` as record `r`: read every field, and accept iff the values are legal and encode
back to exactly `w`. -/
def _root_.Vspa.Target.Record.matchCode (r : Record) (w : Nat) : Option (List Nat) :=
  let vals := r.fields.map (fun f => gather f.pos w)
  if valsOk r.fields vals && r.code vals == w then some vals else none

/-- Encode with respect to a record list: the instruction's family and code. -/
def encodeIn (rs : List Record) (i : Insn) : Option (Family × Nat) :=
  match rs[i.enc]? with
  | some r => if valsOk r.fields i.vals then some (r.family, r.code i.vals) else none
  | none => none

def decodeFrom (fam : Family) (w : Nat) : Nat → List Record → Option Insn
  | _, [] => none
  | k, r :: rs =>
    if r.family = fam then
      match r.matchCode w with
      | some v => some ⟨k, v⟩
      | none => decodeFrom fam w (k + 1) rs
    else decodeFrom fam w (k + 1) rs

/-- Decode a family-local code: the first record of the family that matches. -/
def decodeIn (rs : List Record) (fam : Family) (w : Nat) : Option Insn := decodeFrom fam w 0 rs

/-! ## Well-formedness and disjointness (decidable) -/

def allPos (r : Record) : List Nat := r.fields.flatMap (·.pos)

/-- Field positions are distinct, fields do not share positions, and the opcode bits avoid them. -/
def WF (r : Record) : Prop :=
  (∀ f ∈ r.fields, f.pos.Nodup) ∧
  r.fields.Pairwise (fun f g => ∀ p ∈ f.pos, p ∉ g.pos) ∧
  (∀ f ∈ r.fields, ∀ p ∈ f.pos, r.fixed.testBit p = false)

def wfB (r : Record) : Bool :=
  r.fields.all (fun f => decide f.pos.Nodup) &&
  decide (r.fields.Pairwise (fun f g => ∀ p ∈ f.pos, p ∉ g.pos)) &&
  r.fields.all (fun f => avoids r.fixed f.pos)

theorem wfB_iff (r : Record) : wfB r = true → WF r := by
  intro h
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, fun f hf => (avoids_iff _ _).1 (h.2 f hf)⟩

/-- Some bit is opcode in both records and differs, or some register/keyword field of one record
lies on opcode bits of the other whose value there is not a legal code of the field. -/
def disjointB (a b : Record) : Bool :=
  (List.range (max a.family.width b.family.width)).any (fun q =>
      !(allPos a).contains q && !(allPos b).contains q && (a.fixed.testBit q != b.fixed.testBit q)) ||
  a.fields.any (fun f => match f.allowed with
      | some l => (allPos b).all (fun p => !f.pos.contains p) && !l.contains (gather f.pos b.fixed)
      | none => false) ||
  b.fields.any (fun f => match f.allowed with
      | some l => (allPos a).all (fun p => !f.pos.contains p) && !l.contains (gather f.pos a.fixed)
      | none => false)

/-- Record `k` of `rs` is canonical: every earlier record of its family is disjoint from it. -/
def canonicalB (rs : List Record) (k : Nat) : Bool :=
  match rs[k]? with
  | none => false
  | some r => (List.range k).all (fun j => match rs[j]? with
      | some q => !decide (q.family = r.family) || disjointB q r
      | none => true)

/-! ## Field-level lemmas -/

theorem testBit_encodeFields (fs : List Field) (vs : List Nat) (q : Nat) (h : ∀ f ∈ fs, q ∉ f.pos) :
    (encodeFields fs vs).testBit q = false := by
  induction fs generalizing vs with
  | nil => simp [encodeFields]
  | cons f fs ih =>
    cases vs with
    | nil => simp [encodeFields]
    | cons v vs =>
      simp only [List.mem_cons, forall_eq_or_imp] at h
      simp only [encodeFields, Nat.testBit_or, testBit_scatter_of_not_mem _ _ _ h.1, ih vs h.2,
        Bool.or_false]

theorem gather_all (fs : List Field) (vs : List Nat) (rest : Nat)
    (hn : ∀ f ∈ fs, f.pos.Nodup) (hd : fs.Pairwise (fun f g => ∀ p ∈ f.pos, p ∉ g.pos))
    (hok : valsOk fs vs = true) (hr : ∀ f ∈ fs, ∀ p ∈ f.pos, rest.testBit p = false) :
    fs.map (fun f => gather f.pos (encodeFields fs vs ||| rest)) = vs := by
  induction fs generalizing vs rest with
  | nil => cases vs <;> simp_all [valsOk]
  | cons f fs ih =>
    cases vs with
    | nil => simp [valsOk] at hok
    | cons v vs =>
      simp only [valsOk, Bool.and_eq_true, fieldOk, decide_eq_true_eq] at hok
      simp only [List.mem_cons, forall_eq_or_imp] at hn hr
      rw [List.pairwise_cons] at hd
      simp only [List.map_cons, encodeFields, List.cons.injEq]
      constructor
      · rw [Nat.or_assoc]
        apply gather_scatter_or _ _ _ hn.1 hok.1.1
        intro p hp
        rw [Nat.testBit_or, hr.1 p hp, Bool.or_false]
        exact testBit_encodeFields _ _ _ (fun g hg => hd.1 g hg p hp)
      · have : ∀ g ∈ fs, gather g.pos (scatter f.pos v ||| encodeFields fs vs ||| rest) =
            gather g.pos (encodeFields fs vs ||| (scatter f.pos v ||| rest)) := by
          intro g _
          rw [Nat.or_comm (scatter f.pos v), Nat.or_assoc]
        rw [List.map_congr_left this]
        apply ih vs _ hn.2 hd.2 hok.2
        intro g hg p hp
        rw [Nat.testBit_or, hr.2 g hg p hp, Bool.or_false]
        apply testBit_scatter_of_not_mem
        intro hpf
        exact hd.1 g hg p hpf hp

theorem code_map (r : Record) (vs : List Nat) (hw : WF r) (hok : valsOk r.fields vs = true) :
    r.fields.map (fun f => gather f.pos (r.code vs)) = vs := by
  unfold Vspa.Target.Record.code
  rw [Nat.or_comm]
  exact gather_all _ _ _ hw.1 hw.2.1 hok hw.2.2

theorem matchCode_code (r : Record) (vs : List Nat) (hw : WF r) (hok : valsOk r.fields vs = true) :
    r.matchCode (r.code vs) = some vs := by
  simp only [Vspa.Target.Record.matchCode, code_map r vs hw hok, hok, Bool.true_and, beq_self_eq_true,
    if_true]

theorem matchCode_sound (r : Record) (w : Nat) (vs : List Nat) (h : r.matchCode w = some vs) :
    valsOk r.fields vs = true ∧ r.code vs = w := by
  simp only [Vspa.Target.Record.matchCode] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc
  · exact absurd h (by simp)

theorem fieldOk_of_map (fs : List Field) (g : Field → Nat) (h : valsOk fs (fs.map g) = true) :
    ∀ f ∈ fs, fieldOk f (g f) = true := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, valsOk, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

theorem mem_allPos {r : Record} {f : Field} {p : Nat} (hf : f ∈ r.fields) (hp : p ∈ f.pos) :
    p ∈ allPos r := List.mem_flatMap.2 ⟨f, hf, hp⟩

theorem testBit_code_of_not_mem (r : Record) (vs : List Nat) (q : Nat) (hq : q ∉ allPos r) :
    (r.code vs).testBit q = r.fixed.testBit q := by
  unfold Vspa.Target.Record.code
  rw [Nat.testBit_or, testBit_encodeFields _ _ _ (fun f hf hp => hq (mem_allPos hf hp)),
    Bool.or_false]

/-- A field of `x` that lies on opcode bits of `y`: reading it from `y`'s code gives `y`'s opcode
bits there. -/
theorem gather_code_of_avoid (y : Record) (vs : List Nat) (ps : List Nat)
    (h : ∀ p ∈ allPos y, p ∉ ps) : gather ps (y.code vs) = gather ps y.fixed := by
  unfold Vspa.Target.Record.code
  apply gather_or_of_avoid
  intro p hp
  exact testBit_encodeFields _ _ _ (fun f hf hpf => h p (mem_allPos hf hpf) hp)

theorem side_disjoint (x y : Record) (vx vy : List Nat) (hwx : WF x) (hox : valsOk x.fields vx = true)
    (f : Field) (hf : f ∈ x.fields) (l : List Nat) (hl : f.allowed = some l)
    (hav : ∀ p ∈ allPos y, p ∉ f.pos) (hnot : l.contains (gather f.pos y.fixed) = false) :
    x.code vx ≠ y.code vy := by
  intro heq
  have hm := code_map x vx hwx hox
  have hall := fieldOk_of_map x.fields (fun f => gather f.pos (x.code vx)) (by rw [hm]; exact hox) f hf
  simp only [fieldOk, hl, Bool.and_eq_true] at hall
  rw [heq, gather_code_of_avoid y vy f.pos hav, hnot] at hall
  exact absurd hall.2 (by simp)

theorem disjointB_sound (a b : Record) (va vb : List Nat) (hwa : WF a) (hwb : WF b)
    (hoa : valsOk a.fields va = true) (hob : valsOk b.fields vb = true) (hd : disjointB a b = true) :
    a.code va ≠ b.code vb := by
  simp only [disjointB, Bool.or_eq_true, List.any_eq_true] at hd
  rcases hd with (⟨q, _, hq⟩ | ⟨f, hf, hfa⟩) | ⟨f, hf, hfb⟩
  · intro heq
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hq
    have h1 := testBit_code_of_not_mem a va q (by simpa using hq.1.1)
    have h2 := testBit_code_of_not_mem b vb q (by simpa using hq.1.2)
    exact hq.2 (by rw [← h1, ← h2, heq])
  · split at hfa
    · rename_i l hl
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hfa
      exact side_disjoint a b va vb hwa hoa f hf l hl
        (fun p hp hpf => by have := hfa.1 p hp; simp_all) (by simpa using hfa.2)
    · simp at hfa
  · split at hfb
    · rename_i l hl
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hfb
      exact fun heq => side_disjoint b a vb va hwb hob f hf l hl
        (fun p hp hpf => by have := hfb.1 p hp; simp_all) (by simpa using hfb.2) heq.symm
    · simp at hfb

/-! ## Decoder correctness -/

theorem decodeFrom_sound (rs : List Record) (fam : Family) (w k : Nat) (i : Insn)
    (h : decodeFrom fam w k rs = some i) :
    ∃ r, rs[i.enc - k]? = some r ∧ k ≤ i.enc ∧ r.family = fam ∧ valsOk r.fields i.vals = true ∧
      r.code i.vals = w := by
  induction rs generalizing k with
  | nil => simp [decodeFrom] at h
  | cons r rs ih =>
    simp only [decodeFrom] at h
    split at h
    · rename_i hf
      split at h
      · rename_i v hv
        simp only [Option.some.injEq] at h
        subst h
        have := matchCode_sound r w v hv
        exact ⟨r, by simp, Nat.le_refl _, hf, this.1, this.2⟩
      · obtain ⟨r', h1, h2, h3⟩ := ih (k + 1) h
        refine ⟨r', ?_, by omega, h3⟩
        have : i.enc - k = (i.enc - (k + 1)) + 1 := by omega
        rw [this]; simpa using h1
    · obtain ⟨r', h1, h2, h3⟩ := ih (k + 1) h
      refine ⟨r', ?_, by omega, h3⟩
      have : i.enc - k = (i.enc - (k + 1)) + 1 := by omega
      rw [this]; simpa using h1

/-- Soundness: a decoded instruction encodes back to the decoded code. -/
theorem decodeIn_sound (rs : List Record) (fam : Family) (w : Nat) (i : Insn)
    (h : decodeIn rs fam w = some i) : encodeIn rs i = some (fam, w) := by
  obtain ⟨r, h1, _, h3, h4, h5⟩ := decodeFrom_sound rs fam w 0 i h
  simp only [Nat.sub_zero] at h1
  simp [encodeIn, h1, h4, h5, h3]

theorem decodeFrom_hit (fam : Family) (w : Nat) (pre : List Record) (r : Record) (post : List Record)
    (k : Nat) (v : List Nat) (hpre : ∀ q ∈ pre, q.family = fam → q.matchCode w = none)
    (hf : r.family = fam) (hm : r.matchCode w = some v) :
    decodeFrom fam w k (pre ++ r :: post) = some ⟨k + pre.length, v⟩ := by
  induction pre generalizing k with
  | nil => simp [decodeFrom, hf, hm]
  | cons q pre ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hpre
    simp only [List.cons_append, decodeFrom]
    have e : k + (q :: pre).length = (k + 1) + pre.length := by simp; omega
    rw [e]
    split
    · rename_i hq
      rw [hpre.1 hq]
      exact ih (k + 1) hpre.2
    · exact ih (k + 1) hpre.2

theorem decodeFrom_some_of_match (fam : Family) (w : Nat) (pre : List Record) (r : Record)
    (post : List Record) (k : Nat) (v : List Nat) (hf : r.family = fam) (hm : r.matchCode w = some v) :
    (decodeFrom fam w k (pre ++ r :: post)).isSome := by
  induction pre generalizing k with
  | nil => simp [decodeFrom, hf, hm]
  | cons q pre ih =>
    simp only [List.cons_append, decodeFrom]
    split
    · split
      · simp
      · exact ih (k + 1)
    · exact ih (k + 1)

/-- Completeness: every encodable instruction is decoded, to an instruction with the same code
(itself, or an alias of it). -/
theorem decodeIn_complete (rs : List Record) (hwf : ∀ r ∈ rs, WF r) (i : Insn) (fam : Family)
    (w : Nat) (he : encodeIn rs i = some (fam, w)) :
    ∃ j, decodeIn rs fam w = some j ∧ encodeIn rs j = some (fam, w) := by
  unfold encodeIn at he
  split at he
  · rename_i r hr
    split at he
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨hf, hw⟩ := he
      have hlt : i.enc < rs.length := by
        rcases Nat.lt_or_ge i.enc rs.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hr
      have hsplit : rs = rs.take i.enc ++ r :: rs.drop (i.enc + 1) := by
        have := List.getElem?_eq_some_iff.1 hr
        obtain ⟨hl, he⟩ := this
        rw [← he]; simp
      have hm := matchCode_code r i.vals (hwf r (List.mem_of_getElem? hr)) hok
      have hs := decodeFrom_some_of_match fam w (rs.take i.enc) r (rs.drop (i.enc + 1)) 0 i.vals hf
        (by rw [← hw]; exact hm)
      rw [← hsplit] at hs
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨j, hj, decodeIn_sound rs fam w j hj⟩
    · simp at he
  · simp at he

/-- Round trip: an instruction of a canonical record decodes to itself. -/
theorem decodeIn_encode (rs : List Record) (hwf : ∀ r ∈ rs, WF r) (i : Insn)
    (hc : canonicalB rs i.enc = true) (fam : Family) (w : Nat) (he : encodeIn rs i = some (fam, w)) :
    decodeIn rs fam w = some i := by
  unfold encodeIn at he
  split at he
  · rename_i r hr
    split at he
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨hf, hw⟩ := he
      have hsplit : rs = rs.take i.enc ++ r :: rs.drop (i.enc + 1) := by
        obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hr
        rw [← he]; simp
      have hlen : (rs.take i.enc).length = i.enc := by
        obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.1 hr
        simp; omega
      have hwr := hwf r (List.mem_of_getElem? hr)
      have hm := matchCode_code r i.vals hwr hok
      unfold decodeIn
      rw [hsplit]
      have := decodeFrom_hit fam w (rs.take i.enc) r (rs.drop (i.enc + 1)) 0 i.vals ?_ hf
        (by rw [← hw]; exact hm)
      · rw [this, hlen]; simp
      · intro q hq hqf
        cases hqm : q.matchCode w with
        | none => rfl
        | some vq =>
          exfalso
          obtain ⟨hoq, hcq⟩ := matchCode_sound q w vq hqm
          obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq
          have hjk : j < i.enc := by simpa [hlen] using hj
          simp only [canonicalB, hr, List.all_eq_true, List.mem_range] at hc
          have hcj := hc j hjk
          have hqj : rs[j]? = some q := by
            rw [← hjq, List.getElem_take]
            simp
          rw [hqj] at hcj
          simp [hqf, hf] at hcj
          have hwq := hwf q (List.mem_of_mem_take hq)
          exact disjointB_sound q r vq i.vals hwq hwr hoq hok hcj (by rw [hcq, hw])
    · simp at he
  · simp at he

/-! ## The VSPA2 description -/

/-- Encode an instruction of the VSPA2 description: its family and family-local code. -/
def encode (i : Insn) : Option (Family × Nat) := encodeIn records.toList i

/-- Decode a family-local code of the VSPA2 description. -/
def decode (fam : Family) (w : Nat) : Option Insn := decodeIn records.toList fam w

/-- Every record of the description is well-formed (decided). -/
theorem records_wf : records.toList.all wfB = true := by decide +kernel

/-- The records listed as canonical are canonical (decided). -/
theorem records_canonical : canonicalRecords.all (canonicalB records.toList) = true := by decide +kernel

theorem records_WF : ∀ r ∈ records.toList, WF r := by
  intro r hr
  exact wfB_iff r (List.all_eq_true.1 records_wf r hr)

theorem decode_sound (fam : Family) (w : Nat) (i : Insn) (h : decode fam w = some i) :
    encode i = some (fam, w) := decodeIn_sound _ fam w i h

theorem decode_complete (i : Insn) (fam : Family) (w : Nat) (h : encode i = some (fam, w)) :
    ∃ j, decode fam w = some j ∧ encode j = some (fam, w) :=
  decodeIn_complete _ records_WF i fam w h

/-- **`decode (encode i) = some i`** for every instruction of a canonical record. -/
theorem decode_encode (i : Insn) (hi : i.enc ∈ canonicalRecords) (fam : Family) (w : Nat)
    (h : encode i = some (fam, w)) : decode fam w = some i :=
  decodeIn_encode _ records_WF i (List.all_eq_true.1 records_canonical _ hi) fam w h

end Vspa.Encode
