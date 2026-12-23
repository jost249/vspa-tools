/-
Bit fields of an encoding: value bit `i` lives at code bit `pos[i]` (`scatter`), and is read back
with `gather`. The positions of one field are distinct; then `gather ∘ scatter` is the identity on
values that fit the field, whatever other bits the code carries outside the field.
-/

namespace Vspa.Encode

/-- Place the low `ps.length` bits of `u` at the positions `ps`. -/
def scatter : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, u => (if u % 2 = 1 then 2 ^ p else 0) ||| scatter ps (u / 2)

/-- Read the bits at positions `ps` of `w` as a number (bit `i` from `ps[i]`). -/
def gather : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, w => (if w.testBit p then 1 else 0) + 2 * gather ps w

/-- Mask of a field: all its positions set. -/
def maskOf (ps : List Nat) : Nat := scatter ps (2 ^ ps.length - 1)

/-- `w` has no bit set at any of the positions `ps` (Boolean, for `decide`). -/
def avoids (w : Nat) (ps : List Nat) : Bool := ps.all (fun p => !w.testBit p)

theorem testBit_scatter_of_not_mem (ps : List Nat) (u q : Nat) (h : q ∉ ps) :
    (scatter ps u).testBit q = false := by
  induction ps generalizing u with
  | nil => simp [scatter]
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [scatter, Nat.testBit_or, ih (u / 2) h.2, Bool.or_false]
    split
    · simp [Nat.testBit_two_pow]; omega
    · simp

theorem gather_or_of_avoid (ps : List Nat) (a b : Nat) (h : ∀ p ∈ ps, b.testBit p = false) :
    gather ps (a ||| b) = gather ps a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [gather, Nat.testBit_or, h.1, Bool.or_false, ih h.2]

theorem gather_lt (ps : List Nat) (w : Nat) : gather ps w < 2 ^ ps.length := by
  induction ps with
  | nil => simp [gather]
  | cons p ps ih =>
    simp only [gather, List.length_cons, Nat.pow_succ']
    split <;> omega

theorem gather_scatter (ps : List Nat) (u : Nat) (hn : ps.Nodup) :
    gather ps (scatter ps u) = u % 2 ^ ps.length := by
  induction ps generalizing u with
  | nil => simp [gather, Nat.mod_one]
  | cons p ps ih =>
    rw [List.nodup_cons] at hn
    have hb : (scatter (p :: ps) u).testBit p = decide (u % 2 = 1) := by
      simp only [scatter, Nat.testBit_or, testBit_scatter_of_not_mem ps (u / 2) p hn.1, Bool.or_false]
      split <;> simp [*]
    have hr : gather ps (scatter (p :: ps) u) = (u / 2) % 2 ^ ps.length := by
      simp only [scatter]
      rw [Nat.or_comm, gather_or_of_avoid]
      · exact ih (u / 2) hn.2
      · intro q hq
        split
        · simp only [Nat.testBit_two_pow, decide_eq_false_iff_not]
          intro hpq; exact hn.1 (hpq ▸ hq)
        · simp
    simp only [gather, hb, hr, List.length_cons, Nat.pow_succ', Nat.mod_mul]
    by_cases h : u % 2 = 1 <;> simp [h] <;> omega

/-- The field round trip with unrelated bits around it. -/
theorem gather_scatter_or (ps : List Nat) (u rest : Nat) (hn : ps.Nodup)
    (hu : u < 2 ^ ps.length) (hr : ∀ p ∈ ps, rest.testBit p = false) :
    gather ps (scatter ps u ||| rest) = u := by
  rw [gather_or_of_avoid ps _ _ hr, gather_scatter ps u hn, Nat.mod_eq_of_lt hu]

theorem avoids_iff (w : Nat) (ps : List Nat) : avoids w ps = true ↔ ∀ p ∈ ps, w.testBit p = false := by
  simp [avoids]

end Vspa.Encode
