import VspaModel.Fecu.Matrices
/-
The LDPC encoder of the FECU, as a function on bits, and the proof that what it writes is a codeword: every parity check of the
code is zero, for all inputs (`encode_check`). The proof uses only the shape that the twelve matrices share (`Code.shaped`, a
small check by `decide`): the parity columns are one column with three entries and then a double diagonal.
-/

namespace Vspa.Fecu

/-- The xor of `f 0 … f (n - 1)`. -/
def xorSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xorSum n f ^^ f n

theorem xorSum_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i, i < n → f i = g i) : xorSum n f = xorSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorSum, xorSum, ih fun i hi => h i (by omega), h n (by omega)]

theorem xorSum_false {n : Nat} {f : Nat → Bool} (h : ∀ i, i < n → f i = false) : xorSum n f = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorSum, ih fun i hi => h i (by omega), h n (by omega)]; rfl

theorem xorSum_xor (n : Nat) (f g : Nat → Bool) : xorSum n (fun i => f i ^^ g i) = (xorSum n f ^^ xorSum n g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorSum, ih]; cases xorSum n f <;> cases xorSum n g <;> cases f n <;> cases g n <;> rfl

theorem xorSum_add (a b : Nat) (f : Nat → Bool) : xorSum (a + b) f = (xorSum a f ^^ xorSum b (fun i => f (a + i))) := by
  induction b with
  | zero => simp [xorSum]
  | succ b ih => rw [← Nat.add_assoc, xorSum, ih, xorSum, Bool.xor_assoc]

/-- A sum with one term that may be set. -/
theorem xorSum_single (n k : Nat) (v : Bool) : xorSum n (fun i => if i = k then v else false) = (decide (k < n) && v) := by
  induction n with
  | zero => simp [xorSum]
  | succ n ih =>
    rw [xorSum, ih]
    by_cases h : n = k
    · subst h; simp
    · have : (k < n + 1) = (k < n) := by apply propext; omega
      simp [h, this]

/-- An LDPC code: block size `z`, `mb` block rows, base matrix with 24 columns. -/
structure Code where
  z : Nat
  mb : Nat
  base : Array (Array Int)

namespace Code
variable (C : Code)

/-- Information columns. -/
def kb : Nat := 24 - C.mb
/-- Coded bits, information bits. -/
def n : Nat := 24 * C.z
def k : Nat := C.kb * C.z

def entry (i j : Nat) : Int := (C.base.getD i #[]).getD j (-1)

/-- What block column `j` with shift `s` adds to check `t` of its block row. -/
def term (s : Int) (c : Nat → Bool) (j t : Nat) : Bool :=
  if s < 0 then false else c (j * C.z + (t + s.toNat) % C.z)

/-- The parity check `t` of block row `i`: `(H · c)` at row `i * z + t`. -/
def check (c : Nat → Bool) (i t : Nat) : Bool := xorSum 24 fun j => C.term (C.entry i j) c j t

/-- The information part of that check. -/
def info (u : Nat → Bool) (i t : Nat) : Bool := xorSum C.kb fun j => C.term (C.entry i j) u j t

/-- The first parity block. -/
def p0 (u : Nat → Bool) (t : Nat) : Bool := xorSum C.mb fun i => C.info u i t

/-- Parity block `d + 1`. -/
def pn (u : Nat → Bool) : Nat → Nat → Bool
  | 0, t => C.info u 0 t ^^ C.p0 u ((t + 1) % C.z)
  | d + 1, t => C.info u (d + 1) t ^^ pn u d t ^^ (if d + 1 = C.mb / 2 then C.p0 u t else false)

def parity (u : Nat → Bool) : Nat → Nat → Bool
  | 0, t => C.p0 u t
  | d + 1, t => C.pn u d t

/-- The codeword of the information bits `u`: first `u`, then the parity blocks. -/
def encode (u : Nat → Bool) (x : Nat) : Bool :=
  if x < C.k then u x else C.parity u ((x - C.k) / C.z) ((x - C.k) % C.z)

/-- The parity columns: column `kb` has shift 1 in the first and the last row and 0 in the middle one, then two diagonals. -/
def parityEntry (i d : Nat) : Int :=
  match d with
  | 0 => if i = 0 ∨ i + 1 = C.mb then 1 else if i = C.mb / 2 then 0 else -1
  | d + 1 => if i = d ∨ i = d + 1 then 0 else -1

/-- The shape that the proof needs. -/
def shaped : Bool :=
  decide (1 < C.z ∧ 4 ≤ C.mb ∧ C.mb < 24) &&
    (List.range C.mb).all fun i => (List.range C.mb).all fun d => C.entry i (C.kb + d) == C.parityEntry i d

theorem encode_info (u : Nat → Bool) {x : Nat} (h : x < C.k) : C.encode u x = u x := by simp [encode, h]

theorem encode_parity (hz : 0 < C.z) (u : Nat → Bool) {d t : Nat} (h : t < C.z) :
    C.encode u ((C.kb + d) * C.z + t) = C.parity u d t := by
  have e : (C.kb + d) * C.z + t - C.k = t + C.z * d := by
    simp only [k, Nat.add_mul, Nat.mul_comm C.z d]; omega
  have g : ¬ (C.kb + d) * C.z + t < C.k := by simp only [k, Nat.add_mul]; omega
  rw [encode, if_neg g, e, Nat.add_mul_div_left _ _ hz, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_add]

/-- The recursion, solved: parity block `d + 1` is the sum of the first `d + 1` rows, and the first block once or twice. -/
theorem pn_eq (u : Nat → Bool) (t : Nat) (hm : 0 < C.mb / 2) (d : Nat) :
    C.pn u d t = (xorSum (d + 1) (fun i => C.info u i t) ^^ C.p0 u ((t + 1) % C.z) ^^ (decide (C.mb / 2 ≤ d) && C.p0 u t)) := by
  induction d with
  | zero => simp [pn, xorSum, Nat.not_le.2 hm]
  | succ d ih =>
    have hs : xorSum (d + 1 + 1) (fun i => C.info u i t) = (xorSum (d + 1) (fun i => C.info u i t) ^^ C.info u (d + 1) t) := rfl
    rw [pn, ih, hs]
    generalize xorSum (d + 1) (fun i => C.info u i t) = a
    generalize C.info u (d + 1) t = b
    generalize C.p0 u ((t + 1) % C.z) = q
    generalize C.p0 u t = p
    by_cases h1 : d + 1 = C.mb / 2
    · have h2 : ¬ C.mb / 2 ≤ d := by omega
      have h3 : C.mb / 2 ≤ d + 1 := by omega
      simp only [h1, h2, if_true]
      cases a <;> cases b <;> cases q <;> cases p <;> simp
    · have h3 : decide (C.mb / 2 ≤ d + 1) = decide (C.mb / 2 ≤ d) := by
        apply decide_eq_decide.2; omega
      simp only [h1, h3, if_false]
      cases a <;> cases b <;> cases q <;> cases p <;> cases decide (C.mb / 2 ≤ d) <;> rfl

/-- The parity part of a check, for a matrix of the shape: at most four blocks take part. -/
theorem parity_part (hz : 0 < C.z) (h4 : 4 ≤ C.mb) (u : Nat → Bool) {i t : Nat} (hi : i < C.mb) (ht : t < C.z) :
    xorSum C.mb (fun d => C.term (C.parityEntry i d) (C.encode u) (C.kb + d) t) =
      (C.term (C.parityEntry i 0) (C.encode u) C.kb t ^^ (decide (i + 1 < C.mb) && C.pn u i t) ^^
        (decide (0 < i) && C.pn u (i - 1) t)) := by
  obtain ⟨m, hm⟩ : ∃ m, C.mb = 1 + m := ⟨C.mb - 1, by omega⟩
  rw [hm, xorSum_add]
  have e : ∀ d, d < m → C.term (C.parityEntry i (1 + d)) (C.encode u) (C.kb + (1 + d)) t =
      ((if d = i then C.pn u i t else false) ^^ (if d = i - 1 then (decide (0 < i) && C.pn u (i - 1) t) else false)) := by
    intro d hd
    rw [Nat.add_comm 1 d]
    have hp : C.encode u ((C.kb + (d + 1)) * C.z + t % C.z) = C.pn u d t := by
      rw [Nat.mod_eq_of_lt ht, C.encode_parity hz u ht]; rfl
    by_cases h1 : i = d
    · subst h1
      have h2 : i = i - 1 → ¬ 0 < i := by omega
      by_cases h0 : 0 < i
      · have : ¬ i = i - 1 := by omega
        simp [term, parityEntry, hp, this]
      · have : i = 0 := by omega
        subst this
        simp [term, parityEntry, hp]
    · by_cases h2 : i = d + 1
      · subst h2
        have h3 : ¬ d = d + 1 := by omega
        simp [term, parityEntry, hp]
      · have h3 : ¬ d = i := by omega
        by_cases h4 : d = i - 1
        · have h5 : ¬ 0 < i := by omega
          simp [term, parityEntry, h1, h2, h3, h5]
        · simp [term, parityEntry, h1, h2, h3, h4]
  rw [xorSum_congr e, xorSum_xor, xorSum_single, xorSum_single]
  have a1 : (i < m) = (i + 1 < 1 + m) := by apply propext; omega
  have a2 : (decide (i - 1 < m) && (decide (0 < i) && C.pn u (i - 1) t)) = (decide (0 < i) && C.pn u (i - 1) t) := by
    by_cases h0 : 0 < i
    · have : i - 1 < m := by omega
      simp [this]
    · simp [h0]
  rw [a2]
  simp [xorSum, a1]

/-- **Every codeword of the encoder satisfies every parity check**: `H · c = 0`, for all information bits. -/
theorem encode_check (hs : C.shaped = true) (u : Nat → Bool) {i t : Nat} (hi : i < C.mb) (ht : t < C.z) :
    C.check (C.encode u) i t = false := by
  simp only [shaped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hs
  obtain ⟨⟨hz1, h4, h24⟩, hsh⟩ := hs
  have hz : 0 < C.z := by omega
  have h24' : 24 = C.kb + C.mb := by simp only [kb]; omega
  have hinfo : xorSum C.kb (fun j => C.term (C.entry i j) (C.encode u) j t) = C.info u i t := by
    apply xorSum_congr
    intro j hj
    simp only [term]
    split
    · rfl
    · apply C.encode_info
      have := Nat.mod_lt (t + (C.entry i j).toNat) hz
      calc j * C.z + (t + (C.entry i j).toNat) % C.z < j * C.z + C.z := by omega
        _ = (j + 1) * C.z := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ C.kb * C.z := Nat.mul_le_mul_right _ hj
  have hpar : xorSum C.mb (fun d => C.term (C.entry i (C.kb + d)) (C.encode u) (C.kb + d) t) =
      xorSum C.mb (fun d => C.term (C.parityEntry i d) (C.encode u) (C.kb + d) t) :=
    xorSum_congr fun d hd => by rw [hsh i hi d hd]
  have hx : 0 < C.mb / 2 := by omega
  have hchk : C.check (C.encode u) i t = xorSum (C.kb + C.mb) (fun j => C.term (C.entry i j) (C.encode u) j t) := by
    rw [check, ← h24']
  rw [hchk, xorSum_add, hinfo, hpar, C.parity_part hz h4 u hi ht]
  have q0 : C.encode u (C.kb * C.z + (t + (0 : Int).toNat) % C.z) = C.p0 u t := by
    have := C.encode_parity hz u (d := 0) ht
    rw [Int.toNat_zero, Nat.add_zero, Nat.mod_eq_of_lt ht]; simpa [parity] using this
  have q1 : C.encode u (C.kb * C.z + (t + (1 : Int).toNat) % C.z) = C.p0 u ((t + 1) % C.z) := by
    have := C.encode_parity hz u (d := 0) (Nat.mod_lt (t + 1) hz)
    simpa [parity] using this
  -- three kinds of rows: the first, the last, and those between
  by_cases h0 : i = 0
  · subst h0
    have h1 : 0 + 1 < C.mb := by omega
    simp only [term, parityEntry, true_or, if_true, q1, h1, decide_true, Bool.true_and, Nat.lt_irrefl, decide_false,
      Bool.false_and, Bool.xor_false, pn, show ¬ (1 : Int) < 0 by decide, if_false]
    cases C.info u 0 t <;> cases C.p0 u ((t + 1) % C.z) <;> rfl
  · obtain ⟨e, rfl⟩ : ∃ e, i = e + 1 := ⟨i - 1, by omega⟩
    have hp : 0 < e + 1 := by omega
    by_cases hl : e + 1 + 1 = C.mb
    · have h1 : ¬ e + 1 + 1 < C.mb := by omega
      have h2 : C.mb / 2 ≤ e := by omega
      have hall : C.p0 u t = (xorSum (e + 1) (fun i => C.info u i t) ^^ C.info u (e + 1) t) := by
        rw [p0, ← hl, xorSum]
      simp only [term, parityEntry, hl, or_true, if_true, q1, decide_false, Bool.false_and, hp, decide_true, Bool.true_and,
        Nat.lt_irrefl, Nat.add_sub_cancel, show ¬ (1 : Int) < 0 by decide, if_false, Bool.xor_false]
      rw [C.pn_eq u t hx e, hall]
      simp only [h2, decide_true, Bool.true_and]
      cases C.info u (e + 1) t <;> cases C.p0 u ((t + 1) % C.z) <;> cases xorSum (e + 1) (fun i => C.info u i t) <;> rfl
    · have h1 : e + 1 + 1 < C.mb := by omega
      simp only [h1, decide_true, Bool.true_and, hp, Nat.add_sub_cancel, pn]
      by_cases hm : e + 1 = C.mb / 2
      · have h5 : ¬ C.mb / 2 = 0 := by omega
        have h6 : ¬ C.mb / 2 + 1 = C.mb := by omega
        simp only [term, parityEntry, h5, h6, or_self, if_false, hm, if_true, show ¬ (0 : Int) < 0 by decide, q0]
        cases C.info u (C.mb / 2) t <;> cases C.pn u e t <;> cases C.p0 u t <;> rfl
      · simp only [term, parityEntry, h0, hl, or_self, if_false, hm, show (-1 : Int) < 0 by decide, if_true]
        cases C.info u (e + 1) t <;> cases C.pn u e t <;> rfl

end Code

/-- The twelve codes: `cw` = 0, 1, 2 for 648, 1296, 1944 bits, `rate` = 0 … 3 for 1/2, 2/3, 3/4, 5/6, as in `FECU_LDPC_CONFIG`. -/
def code? : Nat → Nat → Option Code
  | 0, 0 => some ⟨27, 12, base648r12⟩
  | 0, 1 => some ⟨27, 8, base648r23⟩
  | 0, 2 => some ⟨27, 6, base648r34⟩
  | 0, 3 => some ⟨27, 4, base648r56⟩
  | 1, 0 => some ⟨54, 12, base1296r12⟩
  | 1, 1 => some ⟨54, 8, base1296r23⟩
  | 1, 2 => some ⟨54, 6, base1296r34⟩
  | 1, 3 => some ⟨54, 4, base1296r56⟩
  | 2, 0 => some ⟨81, 12, base1944r12⟩
  | 2, 1 => some ⟨81, 8, base1944r23⟩
  | 2, 2 => some ⟨81, 6, base1944r34⟩
  | 2, 3 => some ⟨81, 4, base1944r56⟩
  | _, _ => none

theorem code?_shaped {cw rate : Nat} {C : Code} (h : code? cw rate = some C) : C.shaped = true := by
  unfold code? at h
  split at h <;> first | (cases h; decide) | cases h

/-- **`H · c = 0` for the twelve codes of the FECU**, all information bits and all parity checks. -/
theorem ldpc_codeword {cw rate : Nat} {C : Code} (h : code? cw rate = some C) (u : Nat → Bool) {i t : Nat} (hi : i < C.mb) (ht : t < C.z) :
    C.check (C.encode u) i t = false := C.encode_check (code?_shaped h) u hi ht

end Vspa.Fecu
