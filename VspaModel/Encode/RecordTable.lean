/-
The theorems of `Record.lean` for the generated description `Target.records`: `decode_sound`, `decode_complete`, `decode_encode`. The side conditions are
decided here. No program imports this module.
-/
import VspaModel.Encode.Record

namespace Vspa.Encode

open Vspa.Target

set_option maxRecDepth 100000

/-- Every record of the description is well-formed (decided). -/
theorem records_wf : records.toList.all wfB = true := by decide +kernel

/-! `canonicalB` walks the list from its start for every pair of records and compares the opcodes bit by bit. The kernel would need over 20 GB for that. `check`
goes over the list once and compares whole numbers, which the kernel does at once; `check_sound` says that it is enough. -/

/-- The bits of a record's fields as a number. -/
private def mask (r : Record) : Nat := (allPos r).foldr (fun p m => (1 <<< p) ||| m) 0

private theorem testBit_mask (l : List Nat) (q : Nat) : (l.foldr (fun p m => (1 <<< p) ||| m) 0).testBit q = l.contains q := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons, Nat.testBit_or, ih, List.contains_cons, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : p = q
    · subst h; simp
    · have h' : ¬ q = p := fun e => h e.symm
      simp [h, h']

/-- An opcode bit of both records differs. (With the functions themselves, not their notations: fewer steps for the kernel.) -/
private def differ (a b : Record) : Bool :=
  Bool.not (Nat.beq (Nat.mod (Nat.xor (Nat.lor (Nat.xor a.fixed b.fixed) (Nat.lor (mask a) (mask b))) (Nat.lor (mask a) (mask b))) (Nat.pow 2 b.family.width)) 0)

private theorem differ_sound (a b : Record) (h : differ a b = true) : disjointB a b = true := by
  have hne : (((a.fixed ^^^ b.fixed) ||| (mask a ||| mask b)) ^^^ (mask a ||| mask b)) % 2 ^ b.family.width ≠ 0 := by
    intro e
    change (!Nat.beq ((((a.fixed ^^^ b.fixed) ||| (mask a ||| mask b)) ^^^ (mask a ||| mask b)) % 2 ^ b.family.width) 0) = true at h
    rw [e] at h
    exact absurd h (by decide)
  obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨hw, hq⟩ := hq
  replace hw : q < max a.family.width b.family.width := Nat.lt_of_lt_of_le hw (Nat.le_max_right _ _)
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor, mask, mask, testBit_mask, testBit_mask] at hq
  unfold disjointB
  rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true]
  refine .inl (.inl ⟨q, List.mem_range.2 hw, ?_⟩)
  revert hq
  generalize (allPos a).contains q = x, (allPos b).contains q = y, a.fixed.testBit q = u, b.fixed.testBit q = v
  revert x y u v
  decide

/-- Every canonical record is told apart from the records of its family before it (`seen`). -/
private def check : List Nat → Nat → List Record → List Record → Bool
  | canon, k, seen, r :: rest =>
    match canon with
    | [] => true
    | c :: cs =>
      bif Nat.beq k c then seen.all (fun q => differ q r || !decide (q.family = r.family) || disjointB q r) && check cs (k + 1) (r :: seen) rest
      else check (c :: cs) (k + 1) (r :: seen) rest
  | canon, _, _, [] => canon.isEmpty

private theorem check_sound (rest : List Record) : ∀ (canon : List Nat) (seen : List Record), check canon seen.length seen rest = true →
    ∀ c ∈ canon, canonicalB (seen.reverse ++ rest) c = true := by
  induction rest with
  | nil =>
    intro canon seen h c hc
    cases canon with
    | nil => simp at hc
    | cons => simp [check] at h
  | cons r rest ih =>
    intro canon seen h c hc
    have e : seen.reverse ++ r :: rest = (r :: seen).reverse ++ rest := by simp
    cases canon with
    | nil => simp at hc
    | cons c0 cs =>
      rw [check] at h
      cases hk : Nat.beq seen.length c0 with
      | false =>
        simp only [hk, cond_false] at h
        rw [e]; exact ih (c0 :: cs) (r :: seen) h c hc
      | true =>
        simp only [hk, cond_true, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hc with rfl | hc
        · have hl : seen.length = c := Nat.eq_of_beq_eq_true hk
          have hr : (seen.reverse ++ r :: rest)[c]? = some r := by
            rw [List.getElem?_append_right (by simp [hl])]; simp [hl]
          unfold canonicalB
          rw [hr]
          simp only [List.all_eq_true, List.mem_range]
          intro j hj
          have hj' : j < seen.reverse.length := by simpa [hl] using hj
          rw [List.getElem?_append_left hj', List.getElem?_eq_getElem hj']
          have hm := List.all_eq_true.1 h.1 _ (List.mem_reverse.1 (List.getElem_mem hj'))
          simp only [Bool.or_eq_true] at hm
          rcases hm with (hm | hm) | hm
          · exact (Bool.or_eq_true _ _).symm ▸ .inr (differ_sound _ _ hm)
          · exact (Bool.or_eq_true _ _).symm ▸ .inl hm
          · exact (Bool.or_eq_true _ _).symm ▸ .inr hm
        · rw [e]; exact ih cs (r :: seen) h.2 c hc

private theorem records_check : check canonicalRecords 0 [] records.toList = true := by decide +kernel

/-- The records listed as canonical are canonical (decided). -/
theorem records_canonical : canonicalRecords.all (canonicalB records.toList) = true :=
  List.all_eq_true.2 (check_sound records.toList canonicalRecords [] records_check)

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

/-! The axioms, fixed: another one is an error here. -/

/-- info: 'Vspa.Encode.records_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms records_wf

/-- info: 'Vspa.Encode.records_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms records_canonical

/-- info: 'Vspa.Encode.decode_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decode_sound

/-- info: 'Vspa.Encode.decode_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_complete

/-- info: 'Vspa.Encode.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_encode

end Vspa.Encode
