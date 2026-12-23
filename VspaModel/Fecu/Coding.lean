import VspaModel.Fecu.Ldpc
/-
The other three stages of the FECU's transmit path, as functions on bits: scrambler, convolutional encoder with puncturing,
and the two interleavers (the 802.11 block interleaver behind the convolutional code, the tone mapping behind LDPC). For the
scrambler and the interleavers: the inverse gives the input back. All of it is compared with the ISS in `tests/fecu`.
-/

namespace Vspa.Fecu

/-! ## Scrambler: `x⁷ + x⁴ + 1` -/

/-- One step of the shift register: the new bit is the sum of stages 7 and 4 and goes into stage 1 (bit 0). -/
def lfsrStep (s : Nat) : Nat := (2 * s + (s / 64 + s / 8) % 2) % 128

def lfsr (seed : Nat) : Nat → Nat
  | 0 => seed % 128
  | i + 1 => lfsrStep (lfsr seed i)

/-- Bit `i` of the scrambling sequence. -/
def key (seed i : Nat) : Bool := lfsr seed (i + 1) % 2 == 1

def scramble (seed : Nat) (u : Nat → Bool) (i : Nat) : Bool := u i ^^ key seed i

/-- **Descrambling gives the input back**, for every seed. -/
theorem scramble_scramble (seed : Nat) (u : Nat → Bool) : scramble seed (scramble seed u) = u := by
  funext i; simp [scramble]

/-! ## Convolutional encoder, K = 7, generators 133 and 171 (octal) -/

/-- The input that the encoder sees: the six bits before the `pad` last ones are forced to 0, behind the scrambler, so that the
trellis ends in state 0. -/
def forced (n pad : Nat) (u : Nat → Bool) (i : Nat) : Bool := if n ≤ i + pad + 6 ∧ i + pad < n then false else u i

/-- Which input bits a coded bit adds, as delays. -/
def taps : Nat → List Nat
  | 0 => [0, 2, 3, 5, 6]
  | _ => [0, 1, 2, 3, 6]

/-- Coded bit `g` (0, 1) of step `i`, from start state 0. -/
def mother (u : Nat → Bool) (i g : Nat) : Bool := (taps g).foldl (fun a d => a ^^ (decide (d ≤ i) && u (i - d))) false

/-- The kept positions of one period of the puncture mask, lowest bit first. -/
def kept (mask len : Nat) : List Nat := (List.range len).filter mask.testBit

/-- Output bit `x`: the coded bits `A₀ B₀ A₁ B₁ …` without the punctured ones. -/
def bcc (mask len : Nat) (u : Nat → Bool) (x : Nat) : Bool :=
  let ps := kept mask len
  let m := len * (x / ps.length) + ps.getD (x % ps.length) 0
  mother u (m / 2) (m % 2)

/-! ## Interleavers -/

/-- Written in rows of `ncol`, read in columns: where bit `x` of `nrow * ncol` goes. -/
def transpose (nrow ncol x : Nat) : Nat := nrow * (x % ncol) + x / ncol

theorem transpose_lt {nrow ncol x : Nat} (h : x < nrow * ncol) : transpose nrow ncol x < nrow * ncol := by
  have hc : 0 < ncol := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have h1 : x / ncol < nrow := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have h2 := Nat.mod_lt x hc
  calc nrow * (x % ncol) + x / ncol < nrow * (x % ncol) + nrow := by omega
    _ = nrow * (x % ncol + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ nrow * ncol := Nat.mul_le_mul_left _ h2

theorem transpose_transpose {nrow ncol x : Nat} (h : x < nrow * ncol) : transpose ncol nrow (transpose nrow ncol x) = x := by
  have h1 : x / ncol < nrow := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr : 0 < nrow := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have e1 : (nrow * (x % ncol) + x / ncol) % nrow = x / ncol := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  have e2 : (nrow * (x % ncol) + x / ncol) / nrow = x % ncol := by
    rw [Nat.mul_add_div hr, Nat.div_eq_of_lt h1, Nat.add_zero]
  rw [transpose, transpose, e1, e2, Nat.div_add_mod]

/-- The second step of the block interleaver: a rotation inside each group of `s` bits, by the column. `untwist` turns it back. -/
def twist (s nrow ncol i : Nat) : Nat := s * (i / s) + (i + nrow * ncol - i / nrow) % s
def untwist (s nrow j : Nat) : Nat := s * (j / s) + (j + j / nrow) % s

theorem group (s q r : Nat) (hs : 0 < s) (hr : r < s) : (s * q + r) / s = q ∧ (s * q + r) % s = r := by
  constructor
  · rw [Nat.mul_add_div hs, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- A group of `s` bits lies in one column. -/
theorem column (s m q r : Nat) (hs : 0 < s) (hr : r < s) : (s * q + r) / (s * m) = q / m := by
  rw [← Nat.div_div_eq_div_mul, (group s q r hs hr).1]

theorem twist_lt {s m ncol i : Nat} (hs : 0 < s) (h : i < s * m * ncol) : twist s (s * m) ncol i < s * m * ncol := by
  have h1 : i / s < m * ncol := Nat.div_lt_of_lt_mul (by rwa [← Nat.mul_assoc])
  have h2 := Nat.mod_lt (i + s * m * ncol - i / (s * m)) hs
  calc twist s (s * m) ncol i < s * (i / s) + s := by simp only [twist]; omega
    _ = s * (i / s + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ s * (m * ncol) := Nat.mul_le_mul_left _ h1
    _ = s * m * ncol := by rw [Nat.mul_assoc]

theorem untwist_twist {s m ncol i : Nat} (hs : 0 < s) (_ : i < s * m * ncol) : untwist s (s * m) (twist s (s * m) ncol i) = i := by
  have h2 := Nat.mod_lt (i + s * m * ncol - i / (s * m)) hs
  have g := group s (i / s) _ hs h2
  have c1 : i / (s * m) = i / s / m := by rw [Nat.div_div_eq_div_mul]
  have c2 := column s m (i / s) _ hs h2
  have hle : i / (s * m) ≤ i := Nat.div_le_self _ _
  rw [untwist, twist, g.1, c2, ← c1, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_add_mod]
  have e : i + s * m * ncol - i / (s * m) + i / (s * m) = s * (m * ncol) + i := by rw [← Nat.mul_assoc]; omega
  rw [e, Nat.mul_add_mod, Nat.div_add_mod]

/-- The shape of the 802.11 block interleaver for a channel type and `bp` coded bits for each carrier: rows, columns, group. -/
structure Block where
  s : Nat
  m : Nat
  ncol : Nat

namespace Block
variable (B : Block)
def nrow : Nat := B.s * B.m
def size : Nat := B.nrow * B.ncol
/-- Where coded bit `x` goes, and which one comes to place `y`. -/
def place (x : Nat) : Nat := twist B.s B.nrow B.ncol (transpose B.nrow B.ncol x)
def source (y : Nat) : Nat := transpose B.ncol B.nrow (untwist B.s B.nrow y)

theorem place_lt (hs : 0 < B.s) {x : Nat} (h : x < B.size) : B.place x < B.size := twist_lt hs (transpose_lt h)

theorem source_place (hs : 0 < B.s) {x : Nat} (h : x < B.size) : B.source (B.place x) = x := by
  have a : untwist B.s B.nrow (B.place x) = transpose B.nrow B.ncol x := untwist_twist (m := B.m) hs (transpose_lt h)
  rw [source, a, transpose_transpose h]

def interleave (c : Nat → Bool) (y : Nat) : Bool := c (B.source y)
def deinterleave (o : Nat → Bool) (x : Nat) : Bool := o (B.place x)

/-- **Deinterleaving gives the input back.** -/
theorem deinterleave_interleave (hs : 0 < B.s) (c : Nat → Bool) {x : Nat} (h : x < B.size) :
    B.deinterleave (B.interleave c) x = c x := by rw [deinterleave, interleave, B.source_place hs h]
end Block

/-- The tone mapping: a transposition of the `d * m` carriers, `bp` bits each. -/
structure Tone where
  d : Nat
  m : Nat
  bp : Nat

namespace Tone
variable (T : Tone)
def size : Nat := T.d * T.m * T.bp
def place (x : Nat) : Nat := T.bp * transpose T.d T.m (x / T.bp) + x % T.bp
def source (y : Nat) : Nat := T.bp * transpose T.m T.d (y / T.bp) + y % T.bp

theorem source_place (hb : 0 < T.bp) {x : Nat} (h : x < T.size) : T.source (T.place x) = x := by
  have h1 : x / T.bp < T.d * T.m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have g := group T.bp (transpose T.d T.m (x / T.bp)) _ hb (Nat.mod_lt x hb)
  rw [source, place, g.1, g.2, transpose_transpose h1, Nat.div_add_mod]

def map (c : Nat → Bool) (y : Nat) : Bool := c (T.source y)
def unmap (o : Nat → Bool) (x : Nat) : Bool := o (T.place x)

/-- **Undoing the tone mapping gives the input back.** -/
theorem unmap_map (hb : 0 < T.bp) (c : Nat → Bool) {x : Nat} (h : x < T.size) : T.unmap (T.map c) x = c x := by
  rw [unmap, map, T.source_place hb h]
end Tone

/-- Coded bits for each carrier, from the modulation field. -/
def bitsPerCarrier : Nat → Option Nat
  | 0 => some 1 | 1 => some 2 | 2 => some 4 | 3 => some 6 | 4 => some 8 | 5 => some 10 | _ => none

/-- The block interleaver of a channel type (`bw` 0: 20 MHz of 802.11a, 1 to 3: 20, 40, 80 MHz of 802.11ac). -/
def block? (bw mod : Nat) : Option Block := do
  let bp ← bitsPerCarrier mod
  let s := max 1 (bp / 2)
  match bw with
  | 0 => some ⟨s, 3 * bp / s, 16⟩
  | 1 => some ⟨s, 4 * bp / s, 13⟩
  | 2 => some ⟨s, 6 * bp / s, 18⟩
  | 3 => some ⟨s, 9 * bp / s, 26⟩
  | _ => none

/-- The tone mapping of a channel type (`bw` 1 to 3 as above, 8 to 13: the resource units of 802.11ax). -/
def tone? (bw mod : Nat) : Option Tone := do
  let bp ← bitsPerCarrier mod
  match bw with
  | 1 => some ⟨4, 13, bp⟩
  | 2 => some ⟨6, 18, bp⟩
  | 3 => some ⟨9, 26, bp⟩
  | 8 => some ⟨1, 24, bp⟩
  | 9 => some ⟨3, 16, bp⟩
  | 10 => some ⟨6, 17, bp⟩
  | 11 => some ⟨9, 26, bp⟩
  | 12 => some ⟨12, 39, bp⟩
  | 13 => some ⟨20, 49, bp⟩
  | _ => none

theorem block?_pos {bw mod : Nat} {B : Block} (h : block? bw mod = some B) : 0 < B.s := by
  unfold block? bitsPerCarrier at h
  split at h <;> simp only [bind, Option.bind] at h <;> first | cases h | (split at h <;> first | (cases h; decide) | cases h)

theorem tone?_pos {bw mod : Nat} {T : Tone} (h : tone? bw mod = some T) : 0 < T.bp := by
  unfold tone? bitsPerCarrier at h
  split at h <;> simp only [bind, Option.bind] at h <;> first | cases h | (split at h <;> first | (cases h; decide) | cases h)

end Vspa.Fecu
