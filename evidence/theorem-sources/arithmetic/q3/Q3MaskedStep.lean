import Q3Product

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3MaskedStep

open DeepReviewLocal
open FusedH3
open Q3Carry
open Q3Decoder
open Q3Product
open R110CoupledCarryProbe

/-- The output-plane mask is its explicit sparse set of every-second-bit coordinates. -/
theorem plane3_shape : plane3 = sparseSum (fun i => 3 * i + 2) (fun _ => 1) 256 := by decide

theorem plane3_mem (p : Nat) : plane3.testBit p = true ↔ ∃ i, i < 256 ∧ 3 * i + 2 = p := by
  rw [plane3_shape]
  apply sparseSum_ones_testBit
  intro i j hi hj heq
  omega

/-- The uniform repetition is the base-eight all-one row. -/
def ones256 : Nat := weightedSum (fun _ => 1) 256

theorem rep3_shape : rep3 = ones256 := by decide

/-- A digit of the actual numerical carry prefix at position `3*j+r`. -/
theorem carryPrefix_cell_testBit (coeff : Nat → Nat) (j r : Nat) (hr : r < 3) :
    (carryPrefix coeff (j + 1)).1.testBit (3 * j + r) =
      (carryDigit coeff j).testBit r := by
  have hp := carryPrefix_lt coeff j
  have hpow : (2 : Nat) ^ (3 * j) = 8 ^ j := by rw [Nat.pow_mul]
  calc
    (carryPrefix coeff (j + 1)).1.testBit (3 * j + r) =
        (8 ^ j * carryDigit coeff j + (carryPrefix coeff j).1).testBit (3 * j + r) := by
      rw [carryPrefix_succ_fst]
      ac_rfl
    _ = (carryDigit coeff j).testBit r := by
      rw [← hpow, Nat.testBit_two_pow_mul_add _ (by rw [hpow]; exact hp)]
      simp only [if_neg (show ¬3 * j + r < 3 * j by omega),
        show 3 * j + r - 3 * j = r by omega]

/-- The one-base-weight source representation at an actual coded bit. -/
theorem weighted_cell_testBit (f : Nat → Bool) (i : Nat) (hi : i < 256) :
    (weightedSum (fun j => bit (f j)) 256).testBit (3 * i) = f i := by
  rw [weightedSum_sparse]
  apply bool_eq_of_true_iff
  constructor
  · intro hp
    rcases (sparseSum_bool_testBit (fun j => 3 * j) f 256 (fun a b ha hb => by omega) (3 * i)).1 hp with
      ⟨j, hj, heq, hf⟩
    have hji : j = i := by omega
    simpa [hji] using hf
  · intro hf
    exact (sparseSum_bool_testBit (fun j => 3 * j) f 256
      (fun a b ha hb => by omega) (3 * i)).2 ⟨i, hi, rfl, hf⟩

/-- There are no represented bits above the declared 256-cell range. -/
theorem weighted_outside_testBit (f : Nat → Bool) (i r : Nat) (hi : 256 ≤ i) (hr : r < 3) :
    (weightedSum (fun j => bit (f j)) 256).testBit (3 * i + r) = false := by
  cases hb : (weightedSum (fun j => bit (f j)) 256).testBit (3 * i + r) with
  | false => rfl
  | true =>
    exfalso
    rw [weightedSum_sparse] at hb
    rcases (sparseSum_bool_testBit (fun j => 3 * j) f 256
      (fun a b ha hb => by omega) (3 * i + r)).1 hb with ⟨j, hj, heq, hf⟩
    omega

/-- Coefficient positions other than bit zero of a cell are not represented. -/
theorem weighted_off_phase_testBit (f : Nat → Bool) (i r : Nat) (hr : 0 < r) (hr3 : r < 3) :
    (weightedSum (fun j => bit (f j)) 256).testBit (3 * i + r) = false := by
  cases hb : (weightedSum (fun j => bit (f j)) 256).testBit (3 * i + r) with
  | false => rfl
  | true =>
    exfalso
    rw [weightedSum_sparse] at hb
    rcases (sparseSum_bool_testBit (fun j => 3 * j) f 256
      (fun a b ha hb => by omega) (3 * i + r)).1 hb with ⟨j, hj, heq, hf⟩
    omega

/-- Terminal carries do not leak through the finite output-plane mask. -/
theorem carry_masked_high (coeff : Nat → Nat) (i r : Nat) (hi : 256 ≤ i) (hr : r < 3) :
    (Nat.land (weightedSum (fun k => coeff k + 1) 256) plane3).testBit (3 * i + r) = false := by
  have hplane : plane3.testBit (3 * i + r) = false := by
    cases hp : plane3.testBit (3 * i + r) with
    | false => rfl
    | true =>
      exfalso
      rcases (plane3_mem (3 * i + r)).1 hp with ⟨j, hj, heq⟩
      omega
  rw [Nat.land_eq, Nat.testBit_and, hplane, Bool.and_false]

/-- Bounded positions are stable across the entire carry-prefix accumulator. -/
theorem carryPrefix_bounded_cell_testBit (coeff : Nat → Nat) : ∀ (N i r : Nat),
    i < N → r < 3 → (carryPrefix coeff N).1.testBit (3 * i + r) =
      (carryDigit coeff i).testBit r := by
  intro N
  induction N with
  | zero => intros i r hi hr; omega
  | succ k ih =>
    intros i r hi hr
    by_cases hilast : i = k
    · subst i
      exact carryPrefix_cell_testBit coeff k r hr
    · have hik : i < k := by omega
      have hprevious := carryPrefix_lt coeff k
      have hpow : (2 : Nat) ^ (3 * k) = 8 ^ k := by rw [Nat.pow_mul]
      calc
        (carryPrefix coeff (k + 1)).1.testBit (3 * i + r) =
            (carryPrefix coeff k).1.testBit (3 * i + r) := by
          rw [carryPrefix_succ_fst,
            Nat.add_comm (carryPrefix coeff k).1 (carryDigit coeff k * 8 ^ k),
            Nat.mul_comm (carryDigit coeff k) (8 ^ k),
            ← hpow, Nat.testBit_two_pow_mul_add _ (by rw [hpow]; exact hprevious)]
          simp only [if_pos (show 3 * i + r < 3 * k by omega)]
        _ = (carryDigit coeff i).testBit r := ih i r hik hr

/-- Binary-point selection under the q3 output-plane mask. -/
theorem carry_masked_point (coeff : Nat → Nat) (i : Nat) (hi : i < 256) :
    (Nat.land (weightedSum (fun k => coeff k + 1) 256) plane3).testBit (3 * i + 2) =
      (carryPrefix coeff (i + 1)).1.testBit (3 * i + 2) := by
  have hplane : plane3.testBit (3 * i + 2) = true :=
    (plane3_mem (3 * i + 2)).2 ⟨i, hi, rfl⟩
  have hcanonical : weightedSum (fun k => coeff k + 1) 256 =
      (carryPrefix coeff 256).1 + carryAt coeff 256 * 8 ^ 256 :=
    (carry_telescope coeff 256).symm
  have hlow : (carryPrefix coeff 256).1 < 8 ^ 256 := carryPrefix_lt coeff 256
  have hpower : (2 : Nat) ^ (3 * 256) = 8 ^ 256 := by rw [Nat.pow_mul]
  have hindex : 3 * i + 2 < 768 := by omega
  rw [Nat.land_eq, Nat.testBit_and, hplane, Bool.and_true]
  calc
    (weightedSum (fun k => coeff k + 1) 256).testBit (3 * i + 2) =
        (8 ^ 256 * carryAt coeff 256 + (carryPrefix coeff 256).1).testBit (3 * i + 2) := by
      rw [hcanonical, Nat.add_comm (carryPrefix coeff 256).1 (carryAt coeff 256 * 8 ^ 256),
        Nat.mul_comm (carryAt coeff 256) (8 ^ 256)]
    _ = (carryPrefix coeff 256).1.testBit (3 * i + 2) := by
      rw [← hpower, Nat.testBit_two_pow_mul_add (carryAt coeff 256) hlow (3 * i + 2)]
      simp only [if_pos hindex]
    _ = (carryDigit coeff i).testBit 2 := by
      exact carryPrefix_bounded_cell_testBit coeff 256 i 2 hi (by decide)
    _ = (carryPrefix coeff (i + 1)).1.testBit (3 * i + 2) :=
      (carryPrefix_cell_testBit coeff i 2 (by decide)).symm

theorem carry_masked_offpoint (coeff : Nat → Nat) (i r : Nat) (hr0 : r = 0 ∨ r = 1) :
    (Nat.land (weightedSum (fun k => coeff k + 1) 256) plane3).testBit (3 * i + r) = false := by
  have hplane : plane3.testBit (3 * i + r) = false := by
    cases hp : plane3.testBit (3 * i + r) with
    | false => rfl
    | true =>
      exfalso
      rcases (plane3_mem (3 * i + r)).1 hp with ⟨j, hj, heq⟩
      omega
  rw [Nat.land_eq, Nat.testBit_and, hplane, Bool.and_false]

/-- The exact cyclic Rule 110 image row. -/
def nextCell (row : Nat → Bool) : Nat → Bool :=
  fun i => rule110 (row ((i + 256 - 1) % 256)) (row (i % 256)) (row ((i + 1) % 256))

/-- A selected output-plane point is the guarded Rule 110 cell. -/
theorem masked_cell_rule (row : Nat → Bool) (i : Nat) (hi : i < 256) :
    (Nat.land (weightedSum (fun k => cyclicCoeff 256 row k + 1) 256) plane3).testBit
      (3 * i + 2) = nextCell row i := by
  rw [carry_masked_point (cyclicCoeff 256 row) i hi]
  exact cyclic_carry_rule_bit 256 row (by decide) i

/-- The uniform row and output-plane masks have disjoint supports. -/
theorem ones_land_plane : Nat.land ones256 plane3 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.land_eq, Nat.testBit_and]
  cases hm : plane3.testBit p with
  | false => simp
  | true =>
    rcases (plane3_mem p).1 hm with ⟨i, hi, rfl⟩
    have hone : ones256.testBit (3 * i + 2) = false := by
      unfold ones256
      exact weighted_off_phase_testBit (fun _ : Nat => true) i 2 (by decide) (by decide)
    simp [hone]

/-- The all-zero weighted Bit representation is exactly zero. -/
theorem weightedzero : weightedSum (fun _ => 0) 256 = 0 := by
  simp [weightedSum]

/-- All-one coded coefficients need no cyclic carry hypothesis inside the mask. -/
theorem stepQ3_all_true (row : Nat → Bool) (hall : ∀ i, i < 256 → row i = true) :
    stepQ3 (Q3Decoder.compactWord 1 row) = 0 := by
  have hmod : ∀ j, row (j % 256) = true := fun j =>
    hall (j % 256) (Nat.mod_lt j (by decide))
  have hall_coeff : cyclicCoeff 256 row = fun _ => 7 := by
    funext i
    simp [cyclicCoeff, localCoeff, bit, hmod]
  have hprod : (Q3Decoder.compactWord 1 row * mult3) % modulus3 = 0 := by
    rw [q3_product_mod row, hall_coeff, weightedSum_seven, ← modulus3_shape, Nat.mod_self]
  unfold stepQ3
  dsimp only
  change Nat.shiftRight (Nat.land
    (((Q3Decoder.compactWord 1 row * mult3) % modulus3) + rep3) plane3) 2 = 0
  rw [hprod, Nat.zero_add, rep3_shape, ones_land_plane]
  rfl

/-- The output Boolean word is zero when all 256 coded cells are one. -/
theorem weighted_next_all_true (row : Nat → Bool) (hall : ∀ i, i < 256 → row i = true) :
    weightedSum (fun i => bit (nextCell row i)) 256 = 0 := by
  have hmod : ∀ j, row (j % 256) = true := fun j =>
    hall (j % 256) (Nat.mod_lt j (by decide))
  have hzero : (fun i => bit (nextCell row i)) = (fun _ => 0) := by
    funext i
    simp [nextCell, bit, hmod]
    decide
  rw [hzero, weightedzero]

/-- The nonuniform actual product is already the canonical coefficient word. -/
theorem nonuniform_product (row : Nat → Bool) (hzero : ∃ i, i < 256 ∧ row i = false) :
    (Q3Decoder.compactWord 1 row * mult3) % modulus3 = weightedSum (cyclicCoeff 256 row) 256 := by
  rw [q3_product_mod row]
  exact Nat.mod_eq_of_lt (cyclic_weighted_lt_modulus 256 row (by decide) hzero)

/-- Shifting an output-plane point right by two places it at bit zero of its cell. -/
theorem masked_shift_cell (row : Nat → Bool) (i : Nat) (hi : i < 256) :
    (Nat.shiftRight
      (Nat.land (weightedSum (fun k => cyclicCoeff 256 row k + 1) 256) plane3) 2).testBit
        (3 * i) = nextCell row i := by
  rw [Nat.shiftRight_eq', Nat.testBit_shiftRight]
  have heq : 2 + 3 * i = 3 * i + 2 := by omega
  rw [heq]
  exact masked_cell_rule row i hi

/-- The other two output positions in a cell are rejected by the shifted plane. -/
theorem masked_shift_offpoint (row : Nat → Bool) (i r : Nat) (hr : r = 1 ∨ r = 2) :
    (Nat.shiftRight
      (Nat.land (weightedSum (fun k => cyclicCoeff 256 row k + 1) 256) plane3) 2).testBit
        (3 * i + r) = false := by
  rw [Nat.shiftRight_eq', Nat.testBit_shiftRight]
  rcases hr with rfl | rfl
  · rw [show 2 + (3 * i + 1) = 3 * (i + 1) + 0 by omega]
    exact carry_masked_offpoint (cyclicCoeff 256 row) (i + 1) 0 (Or.inl rfl)
  · rw [show 2 + (3 * i + 2) = 3 * (i + 1) + 1 by omega]
    exact carry_masked_offpoint (cyclicCoeff 256 row) (i + 1) 1 (Or.inr rfl)

/-- The shifted mask has no output above or beyond the 256 cells. -/
theorem masked_shift_high (row : Nat → Bool) (i r : Nat) (hi : 256 ≤ i) (hr : r < 3) :
    (Nat.shiftRight
      (Nat.land (weightedSum (fun k => cyclicCoeff 256 row k + 1) 256) plane3) 2).testBit
        (3 * i + r) = false := by
  rw [Nat.shiftRight_eq', Nat.testBit_shiftRight]
  have hplane : plane3.testBit (2 + (3 * i + r)) = false := by
    cases hp : plane3.testBit (2 + (3 * i + r)) with
    | false => rfl
    | true =>
      exfalso
      rcases (plane3_mem (2 + (3 * i + r))).1 hp with ⟨j, hj, heq⟩
      omega
  rw [Nat.land_eq, Nat.testBit_and, hplane, Bool.and_false]

/-- The masked and shifted cyclic coefficient word is exactly the next Boolean row. -/
theorem masked_shift_eq_weighted_next (row : Nat → Bool) :
    Nat.shiftRight
      (Nat.land (weightedSum (fun k => cyclicCoeff 256 row k + 1) 256) plane3) 2 =
        weightedSum (fun i => bit (nextCell row i)) 256 := by
  apply Nat.eq_of_testBit_eq
  intro p
  have hr : p % 3 < 3 := Nat.mod_lt p (by decide)
  have hsplit : p = 3 * (p / 3) + p % 3 := by
    have hdec := Nat.div_add_mod p 3
    omega
  rw [hsplit]
  by_cases hi : p / 3 < 256
  · have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hcases with hzero | hone | htwo
    · rw [hzero, Nat.add_zero, masked_shift_cell row (p / 3) hi,
        weighted_cell_testBit (nextCell row) (p / 3) hi]
    · rw [masked_shift_offpoint row (p / 3) (p % 3) (by omega),
        weighted_off_phase_testBit (nextCell row) (p / 3) (p % 3) (by omega) hr]
    · rw [masked_shift_offpoint row (p / 3) (p % 3) (by omega),
        weighted_off_phase_testBit (nextCell row) (p / 3) (p % 3) (by omega) hr]
  · have hi' : 256 ≤ p / 3 := Nat.le_of_not_gt hi
    rw [masked_shift_high row (p / 3) (p % 3) hi' hr,
      weighted_outside_testBit (nextCell row) (p / 3) (p % 3) hi' hr]

/-- The nonuniform actual product is already the canonical coefficient word. -/
theorem stepQ3_nonuniform (row : Nat → Bool) (hzero : ∃ i, i < 256 ∧ row i = false) :
    stepQ3 (Q3Decoder.compactWord 1 row) = weightedSum (fun i => bit (nextCell row i)) 256 := by
  unfold stepQ3
  dsimp only
  change Nat.shiftRight (Nat.land
    (((Q3Decoder.compactWord 1 row * mult3) % modulus3) + rep3) plane3) 2 = _
  rw [nonuniform_product row hzero, rep3_shape]
  unfold ones256
  rw [← weightedSum_add]
  exact masked_shift_eq_weighted_next row

/-- Every primitive q3 step computes the exact cyclic Rule 110 successor row. -/
theorem stepQ3_correct (row : Nat → Bool) :
    stepQ3 (Q3Decoder.compactWord 1 row) = weightedSum (fun i => bit (nextCell row i)) 256 := by
  classical
  by_cases hall : ∀ i, i < 256 → row i = true
  · rw [stepQ3_all_true row hall, weighted_next_all_true row hall]
  · have hzero : ∃ i, i < 256 ∧ row i = false := by
      by_cases hno : ∃ i, i < 256 ∧ row i = false
      · exact hno
      · exfalso
        apply hall
        intro i hi
        cases hri : row i with
        | false => exact False.elim (hno ⟨i, hi, hri⟩)
        | true => rfl
    exact stepQ3_nonuniform row hzero

/-- Decoding a primitive q3 step returns the dense cyclic Rule 110 successor. -/
theorem decodeQ3_stepQ3_correct (row : Nat → Bool) :
    decodeQ3 (stepQ3 (Q3Decoder.compactWord 1 row)) = R110P256.word (nextCell row) := by
  calc
    decodeQ3 (stepQ3 (Q3Decoder.compactWord 1 row)) =
        decodeQ3 (weightedSum (fun i => bit (nextCell row i)) 256) :=
      congrArg decodeQ3 (stepQ3_correct row)
    _ = decodeQ3 (Q3Decoder.compactWord 1 (nextCell row)) := by
      rw [Q3Product.compactWord_weighted]
    _ = R110P256.word (nextCell row) := Q3RegularDecoder.decodeQ3_eq_word (nextCell row)

#print axioms carry_masked_point
#print axioms stepQ3_all_true
#print axioms nonuniform_product
#print axioms masked_shift_eq_weighted_next
#print axioms stepQ3_nonuniform
#print axioms stepQ3_correct
#print axioms decodeQ3_stepQ3_correct


end Q3MaskedStep
