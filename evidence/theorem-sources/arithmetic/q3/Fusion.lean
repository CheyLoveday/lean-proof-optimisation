import Extraction

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace FusedH3

open R110Mul2Probe

/-- On a single lane, projection followed by bit-31 extraction gives only the
original bit at position `64*q+31`. -/
theorem projected_testBit_lane (raw q r : Nat) (hq : q < 256) (hr : r < 64) :
    (Nat.land (Nat.shiftRight raw 31) R110P256.laneRep).testBit (64 * q + r) =
      if r = 0 then raw.testBit (64 * q + 31) else false := by
  rw [Nat.land_eq, Nat.testBit_and, R110P256.laneRep_testBit_lane q r hq hr]
  by_cases hr0 : r = 0
  · subst r
    simp only [Nat.add_zero, decide_true, Bool.and_true, ↓reduceIte,
      Nat.shiftRight_eq', Nat.testBit_shiftRight]
    rw [show 31 + 64 * q = 64 * q + 31 by omega]
  · simp [hr0]

/-- Projecting the selected plane and stripping its shift gives the existing
Boolean sparse representation. -/
theorem projected_eq_iso (raw : Nat) :
    Nat.land (Nat.shiftRight raw 31) R110P256.laneRep =
      R110P256.iso (fun i => raw.testBit (64 * i + 31)) := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [R110P256.iso_testBit]
  by_cases hp : p < 64 * 256
  · have hq : p / 64 < 256 := by omega
    have hr : p % 64 < 64 := Nat.mod_lt _ (by decide)
    have hdecomp : p = 64 * (p / 64) + p % 64 := by omega
    by_cases hm : p % 64 = 0
    · calc
        (Nat.land (Nat.shiftRight raw 31) R110P256.laneRep).testBit p =
            (Nat.land (Nat.shiftRight raw 31) R110P256.laneRep).testBit
              (64 * (p / 64) + p % 64) := congrArg _ hdecomp
        _ = if p < 64 * 256 ∧ p % 64 = 0 ∧ p / 64 < 256 then
              raw.testBit (64 * (p / 64) + 31) else false := by
          rw [projected_testBit_lane raw (p / 64) (p % 64) hq hr]
          simp [hp, hm, hq]
    · calc
        (Nat.land (Nat.shiftRight raw 31) R110P256.laneRep).testBit p =
            (Nat.land (Nat.shiftRight raw 31) R110P256.laneRep).testBit
              (64 * (p / 64) + p % 64) := congrArg _ hdecomp
        _ = if p < 64 * 256 ∧ p % 64 = 0 ∧ p / 64 < 256 then
              raw.testBit (64 * (p / 64) + 31) else false := by
          rw [projected_testBit_lane raw (p / 64) (p % 64) hq hr]
          simp [hp, hm, hq]
  · have hb : Nat.land (Nat.shiftRight raw 31) R110P256.laneRep < 2 ^ (64 * 256) := by
      apply Nat.lt_of_le_of_lt _ R110P256.laneRep_lt
      rw [Nat.land_eq]
      exact Nat.and_le_right
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hp]

/-- The exact plane-31 mask has the support of the shifted sparse Boolean
word, without assuming a bound on the raw input. -/
theorem planeMasked_eq_sparse (raw : Nat) :
    Nat.land raw plane31 =
      sparseSum (fun i => 64 * i + 31)
        (bitCoeff (fun i => raw.testBit (64 * i + 31))) 256 := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply bool_eq_of_true_iff
  have hinj : ∀ a b : Nat, a < 256 → b < 256 → 64 * a + 31 = 64 * b + 31 → a = b := by
    intro a b _ _ h
    omega
  have hm := sparseSum_ones_testBit (fun i => 64 * i + 31) 256 hinj p
  have hs := sparseSum_bool_testBit (fun i => 64 * i + 31)
    (fun i => raw.testBit (64 * i + 31)) 256 hinj p
  rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true, plane31_eq, hm, hs]
  constructor
  · rintro ⟨hr, i, hi, heq⟩
    exact ⟨i, hi, heq, heq ▸ hr⟩
  · rintro ⟨i, hi, heq, hf⟩
    exact ⟨heq ▸ hf, i, hi, heq⟩

/-- The plane mask is exactly the shifted, previously projected sparse word. -/
theorem planeMask_eq_shift (raw : Nat) :
    Nat.land raw plane31 =
      Nat.shiftLeft (Nat.land (Nat.shiftRight raw 31) R110P256.laneRep) 31 := by
  calc
    Nat.land raw plane31 = sparseSum (fun i => 64 * i + 31)
        (bitCoeff (fun i => raw.testBit (64 * i + 31))) 256 := planeMasked_eq_sparse raw
    _ = Nat.shiftLeft (R110P256.iso (fun i => raw.testBit (64 * i + 31))) 31 := by
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, iso_eq_sparseSum, sparseSum_mul_pow_right]
    _ = Nat.shiftLeft (Nat.land (Nat.shiftRight raw 31) R110P256.laneRep) 31 := by
      rw [projected_eq_iso]

/-- The extra fused left shift passes through the first product and cancels
exactly against the additional 31 positions in its right shift. -/
theorem shifted_first_product_shift (x : Nat) :
    Nat.shiftRight (Nat.shiftLeft x 31 * a3) 472 = Nat.shiftRight (x * a3) 441 := by
  simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftRight_eq',
    Nat.shiftRight_eq_div_pow]
  rw [show (x * 2 ^ 31) * a3 = (x * a3) * 2 ^ 31 by ac_rfl,
    show 472 = 441 + 31 by decide, Nat.pow_add]
  exact Nat.mul_div_mul_right (x * a3) (2 ^ 441) (Nat.two_pow_pos 31)

/-- The fused and separately projected first extraction masks are identical. -/
theorem fused_first_extraction (raw : Nat) :
    Nat.land (Nat.shiftRight (Nat.land raw plane31 * a3) 472) m3 =
      Nat.land (Nat.shiftRight
        (Nat.land (Nat.shiftRight raw 31) R110P256.laneRep * a3) 441) m3 := by
  rw [planeMask_eq_shift, shifted_first_product_shift]

end FusedH3
