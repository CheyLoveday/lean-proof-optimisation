import Q3IndexSwap

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3RegularDecoder

open R110CoupledCarryProbe
open FusedH3
open Q3Decoder

/-- Every selected position of the second decoder fold belongs to its literal mask. -/
theorem second_mask_preserved (i : Nat) (hi : i < 256) :
    (dmask3_1).testBit (compact 4 i) = true := by
  rw [← decoderMask_1]
  simp only [decoderMask]
  apply (blockMask_testBit 12 4 64 (compact 4 i) (by decide) (by decide) (by decide)).2
  refine ⟨i / 4, by omega, i % 4, Nat.mod_lt _ (by decide), ?_⟩
  unfold compact
  omega

/-- The union bit used by the second decoder fold equals the corresponding
source bit, including the outside-mask exclusions. -/
theorem second_stage_point (f : Nat → Bool) (i : Nat) (hi : i < 256) :
    (Nat.lor (compactWord 2 f) (Nat.shiftRight (compactWord 2 f) 4)).testBit
      (compact 4 i) = f i := by
  rw [Nat.lor_eq, Nat.shiftRight_eq', Nat.testBit_or, Nat.testBit_shiftRight]
  by_cases hi4 : i % 4 < 2
  · have hkeep : compact 4 i = compact 2 i := by
      unfold compact
      have hi_decomp := Nat.div_add_mod i 4
      omega
    have hvalue : (compactWord 2 f).testBit (compact 4 i) = f i := by
      rw [hkeep]
      exact compactWord_at_self 2 (by decide) f i hi
    have hbad : (4 + compact 4 i) % 6 = i % 4 + 4 := by
      unfold compact
      have hdec := Nat.div_add_mod i 4
      have hsum : 4 + ((i % 4) + 12 * (i / 4)) = (i % 4 + 4) + 6 * (2 * (i / 4)) := by
        omega
      rw [hsum, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      omega
    have hother : (compactWord 2 f).testBit (4 + compact 4 i) = false := by
      cases hb : (compactWord 2 f).testBit (4 + compact 4 i) with
      | false => rfl
      | true =>
        exfalso
        rcases (compactWord_testBit 2 (by decide) f (4 + compact 4 i)).1 hb with
          ⟨j, hj, hje, hfj⟩
        have hphase : compact 2 j % 6 = j % 2 := by
          unfold compact
          omega
        have hm := congrArg (fun z : Nat => z % 6) hje
        rw [hphase, hbad] at hm
        have hremi : i % 4 < 4 := Nat.mod_lt _ (by decide)
        have hremj : j % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
    simp [hvalue, hother]
  · have hsource : compact 2 i = compact 4 i + 4 := by
      unfold compact
      have hi_decomp := Nat.div_add_mod i 4
      have hi2 := Nat.div_add_mod (i / 2) 2
      have hi2le : 2 * (i / 2) + i % 2 = i := by omega
      omega
    have hsource_comm : compact 2 i = 4 + compact 4 i :=
      hsource.trans (Nat.add_comm _ _)
    have hvalue : (compactWord 2 f).testBit (4 + compact 4 i) = f i := by
      rw [← hsource_comm]
      exact compactWord_at_self 2 (by decide) f i hi
    have hbad : compact 4 i % 6 = i % 4 := by
      unfold compact
      have hdec := Nat.div_add_mod i 4
      have hsum : (i % 4) + 12 * (i / 4) = (i % 4) + 6 * (2 * (i / 4)) := by
        omega
      rw [hsum, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      omega
    have hother : (compactWord 2 f).testBit (compact 4 i) = false := by
      cases hb : (compactWord 2 f).testBit (compact 4 i) with
      | false => rfl
      | true =>
        exfalso
        rcases (compactWord_testBit 2 (by decide) f (compact 4 i)).1 hb with
          ⟨j, hj, hje, hfj⟩
        have hphase : compact 2 j % 6 = j % 2 := by
          unfold compact
          omega
        have hm := congrArg (fun z : Nat => z % 6) hje
        rw [hphase, hbad] at hm
        have hremi : i % 4 < 4 := Nat.mod_lt _ (by decide)
        have hremj : j % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
    simp [hvalue, hother]

/-- The second actual decoder fold, including its exact mask. -/
theorem second_stage (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord 2 f) (Nat.shiftRight (compactWord 2 f) 4)) dmask3_1 =
      compactWord 4 f := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [Nat.land_eq, Nat.lor_eq, Nat.shiftRight_eq',
    Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
  cases hm : dmask3_1.testBit p with
  | false =>
    simp only [Bool.and_false]
    cases hp : (compactWord 4 f).testBit p with
    | false => rfl
    | true =>
      exfalso
      rcases (compactWord_testBit 4 (by decide) f p).1 hp with ⟨i, hi, hie, hf⟩
      have hm_i := second_mask_preserved i hi
      rw [hie] at hm_i
      simp [hm] at hm_i
  | true =>
    simp only [Bool.and_true]
    rcases (blockMask_testBit 12 4 64 p (by decide) (by decide) (by decide)).1
      (by simpa [← decoderMask_1, decoderMask] using hm) with
      ⟨q, hq, r, hr, hpe⟩
    have hg := grid_index 4 r q hr
    have hi : r + 4 * q < 256 := by omega
    have hc : compact 4 (r + 4 * q) = p := by
      change (r + 4 * q) % 4 + 12 * ((r + 4 * q) / 4) = p
      rw [hg.1, hg.2]
      omega
    have hl := second_stage_point f (r + 4 * q) hi
    have hr := compactWord_at_self 4 (by decide) f (r + 4 * q) hi
    rw [Nat.lor_eq, Nat.shiftRight_eq', Nat.testBit_or, Nat.testBit_shiftRight] at hl
    rw [← hc, hl, hr]

#print axioms second_stage

end Q3RegularDecoder
