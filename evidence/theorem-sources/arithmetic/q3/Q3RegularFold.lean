import Q3SecondFold

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3RegularDecoder

open R110CoupledCarryProbe
open FusedH3
open Q3Decoder

/-- Reconstruct the even-phase source and its next compact coordinate. -/
theorem compact_next_even (n i : Nat) (hn : 0 < n) (he : (i / n) % 2 = 0) :
    compact (2 * n) i = compact n i := by
  let d := i / (2 * n)
  have hsplit : i / n / 2 = d := by
    dsimp [d]
    rw [Nat.mul_comm 2 n, Nat.div_div_eq_div_mul]
  have hdec := Nat.div_add_mod (i / n) 2
  have hq : i / n = 2 * d := by rw [hsplit] at hdec; omega
  have hindex : i = i % n + n * (i / n) := by
    simpa [Nat.add_comm] using (Nat.div_add_mod i n).symm
  have hi_next : i = i % n + (2 * n) * d := by
    calc
      i = i % n + n * (i / n) := hindex
      _ = i % n + n * (2 * d) := by rw [hq]
      _ = i % n + (2 * n) * d := by ac_rfl
  calc
    compact (2 * n) i = compact (2 * n) (i % n + (2 * n) * d) :=
      congrArg (compact (2 * n)) hi_next
    _ = i % n + 6 * n * d := index_swap_even n (i % n) d hn (Nat.mod_lt _ hn)
    _ = compact n i := by
      unfold compact
      rw [hq]
      ac_rfl

/-- Reconstruct the odd-phase source and its next compact coordinate. -/
theorem compact_next_odd (n i : Nat) (hn : 0 < n) (ho : (i / n) % 2 = 1) :
    compact n i = compact (2 * n) i + 2 * n := by
  let d := i / (2 * n)
  have hsplit : i / n / 2 = d := by
    dsimp [d]
    rw [Nat.mul_comm 2 n, Nat.div_div_eq_div_mul]
  have hdec := Nat.div_add_mod (i / n) 2
  have hq : i / n = 2 * d + 1 := by rw [hsplit] at hdec; omega
  have hindex : i = i % n + n * (i / n) := by
    simpa [Nat.add_comm] using (Nat.div_add_mod i n).symm
  have hi_next : i = i % n + n + (2 * n) * d := by
    calc
      i = i % n + n * (i / n) := hindex
      _ = i % n + n * (2 * d + 1) := by rw [hq]
      _ = i % n + n + (2 * n) * d := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl
  have hnext : compact (2 * n) i = i % n + n + 6 * n * d := by
    calc
      compact (2 * n) i = compact (2 * n) (i % n + n + (2 * n) * d) :=
        congrArg (compact (2 * n)) hi_next
      _ = i % n + n + 6 * n * d := index_swap_odd n (i % n) d hn (Nat.mod_lt _ hn)
  calc
    compact n i = i % n + 3 * n + 6 * n * d := by
      unfold compact
      rw [hq, Nat.mul_add, Nat.mul_one]
      ac_rfl
    _ = i % n + n + 6 * n * d + 2 * n := by omega
    _ = compact (2 * n) i + 2 * n := by rw [hnext]

/-- The regular decoder mask, before reduction to a literal. -/
def regularMask (n count : Nat) : Nat := blockMask (6 * n) (2 * n) count

/-- Every used next-stage position belongs to the regular mask. -/
theorem regular_mask_preserved (n i : Nat) (hn : 0 < n) (count : Nat)
    (hq : i / (2 * n) < count) :
    (regularMask n count).testBit (compact (2 * n) i) = true := by
  apply (blockMask_testBit (6 * n) (2 * n) count (compact (2 * n) i)
    (by omega) (by omega) (by omega)).2
  refine ⟨i / (2 * n), hq, i % (2 * n), Nat.mod_lt _ (by omega), ?_⟩
  unfold compact
  simp only [Nat.mul_assoc, Nat.add_comm]
  have hfactor : 6 * (n * (i / (2 * n))) = 3 * (2 * (n * (i / (2 * n)))) := by
    omega
  exact congrArg (fun z : Nat => i % (2 * n) + z) hfactor

/-- The exact regular union at each selected point. -/
theorem regular_stage_point (n : Nat) (hn : 0 < n) (f : Nat → Bool) (i : Nat)
    (hi : i < 256) :
    (Nat.lor (compactWord n f) (Nat.shiftRight (compactWord n f) (2 * n))).testBit
      (compact (2 * n) i) = f i := by
  rw [Nat.lor_eq, Nat.shiftRight_eq', Nat.testBit_or, Nat.testBit_shiftRight]
  have hrem : i % n < n := Nat.mod_lt _ hn
  have hpar : (i / n) % 2 = 0 ∨ (i / n) % 2 = 1 := by omega
  cases hpar with
  | inl he =>
    have hkeep := compact_next_even n i hn he
    have hvalue : (compactWord n f).testBit (compact (2 * n) i) = f i := by
      rw [hkeep]
      exact compactWord_at_self n hn f i hi
    have hbad : (2 * n + compact (2 * n) i) % (6 * n) = i % n + 2 * n := by
      rw [Nat.add_mod, hkeep, compact_phase n i hn, he, Nat.mul_zero, Nat.add_zero,
        Nat.mod_eq_of_lt (show 2 * n < 6 * n by omega)]
      simpa only [Nat.add_comm] using
        (Nat.mod_eq_of_lt (show 2 * n + i % n < 6 * n by omega))
    have hother : (compactWord n f).testBit (2 * n + compact (2 * n) i) = false := by
      cases hb : (compactWord n f).testBit (2 * n + compact (2 * n) i) with
      | false => rfl
      | true =>
        exfalso
        rcases (compactWord_testBit n hn f (2 * n + compact (2 * n) i)).1 hb with
          ⟨j, hj, hje, hfj⟩
        have hmod := congrArg (fun z : Nat => z % (6 * n)) hje
        have hjp : (j / n) % 2 = 0 ∨ (j / n) % 2 = 1 := by omega
        have hremj : j % n < n := Nat.mod_lt _ hn
        rw [compact_phase n j hn, hbad] at hmod
        cases hjp with
        | inl hzero => simp [hzero] at hmod; omega
        | inr hone => rw [hone, Nat.mul_one] at hmod; omega
    simp [hvalue, hother]
  | inr ho =>
    have hsource := compact_next_odd n i hn ho
    have hsource_comm : compact n i = 2 * n + compact (2 * n) i :=
      hsource.trans (Nat.add_comm _ _)
    have hvalue : (compactWord n f).testBit (2 * n + compact (2 * n) i) = f i := by
      rw [← hsource_comm]
      exact compactWord_at_self n hn f i hi
    let d := i / (2 * n)
    have hsplit : i / n / 2 = d := by
      dsimp [d]
      rw [Nat.mul_comm 2 n, Nat.div_div_eq_div_mul]
    have hdec := Nat.div_add_mod (i / n) 2
    have hq : i / n = 2 * d + 1 := by rw [hsplit] at hdec; omega
    have hi_next : i = i % n + n + (2 * n) * d := by
      have hindex : i = i % n + n * (i / n) := by
        simpa [Nat.add_comm] using (Nat.div_add_mod i n).symm
      calc
        i = i % n + n * (i / n) := hindex
        _ = i % n + n * (2 * d + 1) := by rw [hq]
        _ = i % n + n + (2 * n) * d := by
          rw [Nat.mul_add, Nat.mul_one]
          ac_rfl
    have hnext : compact (2 * n) i = i % n + n + 6 * n * d := by
      calc
        compact (2 * n) i = compact (2 * n) (i % n + n + (2 * n) * d) :=
          congrArg (compact (2 * n)) hi_next
        _ = i % n + n + 6 * n * d := index_swap_odd n (i % n) d hn (Nat.mod_lt _ hn)
    have hbad : compact (2 * n) i % (6 * n) = i % n + n := by
      rw [hnext, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      omega
    have hother : (compactWord n f).testBit (compact (2 * n) i) = false := by
      cases hb : (compactWord n f).testBit (compact (2 * n) i) with
      | false => rfl
      | true =>
        exfalso
        rcases (compactWord_testBit n hn f (compact (2 * n) i)).1 hb with
          ⟨j, hj, hje, hfj⟩
        have hmod := congrArg (fun z : Nat => z % (6 * n)) hje
        have hjp : (j / n) % 2 = 0 ∨ (j / n) % 2 = 1 := by omega
        have hremj : j % n < n := Nat.mod_lt _ hn
        rw [compact_phase n j hn, hbad] at hmod
        cases hjp with
        | inl hzero => simp [hzero] at hmod; omega
        | inr hone => rw [hone, Nat.mul_one] at hmod; omega
    simp [hvalue, hother]

/-- A regular fold with exactly 256 represented source cells. -/
theorem regular_stage (n : Nat) (hn : 0 < n) (count : Nat)
    (hcount : count * (2 * n) = 256) (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord n f) (Nat.shiftRight (compactWord n f) (2 * n)))
      (regularMask n count) = compactWord (2 * n) f := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [Nat.land_eq, Nat.lor_eq, Nat.shiftRight_eq', Nat.testBit_and,
    Nat.testBit_or, Nat.testBit_shiftRight]
  cases hm : (regularMask n count).testBit p with
  | false =>
    simp only [Bool.and_false]
    cases hp : (compactWord (2 * n) f).testBit p with
    | false => rfl
    | true =>
      exfalso
      rcases (compactWord_testBit (2 * n) (by omega) f p).1 hp with ⟨i, hi, hie, hf⟩
      have hq : i / (2 * n) < count := by
        apply Nat.div_lt_of_lt_mul
        calc
          i < 256 := hi
          _ = count * (2 * n) := hcount.symm
          _ = 2 * n * count := Nat.mul_comm _ _
      have hm_i := regular_mask_preserved n i hn count hq
      rw [hie] at hm_i
      simp [hm] at hm_i
  | true =>
    simp only [Bool.and_true]
    rcases (blockMask_testBit (6 * n) (2 * n) count p
      (by omega) (by omega) (by omega)).1 hm with ⟨q, hq, r, hr, hpe⟩
    have hg := grid_index (2 * n) r q hr
    have hq_bound : (2 * n) * (q + 1) ≤ 2 * n * count :=
      Nat.mul_le_mul_left (2 * n) (Nat.succ_le_of_lt hq)
    have hi : r + (2 * n) * q < 256 := by
      calc
        r + (2 * n) * q < (2 * n) * q + 2 * n := by omega
        _ = (2 * n) * (q + 1) := by rw [Nat.mul_succ]
        _ ≤ 2 * n * count := hq_bound
        _ = count * (2 * n) := Nat.mul_comm _ _
        _ = 256 := hcount
    have hc : compact (2 * n) (r + (2 * n) * q) = p := by
      change (r + (2 * n) * q) % (2 * n) +
        3 * (2 * n) * ((r + (2 * n) * q) / (2 * n)) = p
      rw [hg.1, hg.2]
      calc
        r + 3 * (2 * n) * q = 6 * n * q + r := by ac_rfl
        _ = p := hpe
    have hl := regular_stage_point n hn f (r + (2 * n) * q) hi
    have hself := compactWord_at_self (2 * n) (by omega) f (r + (2 * n) * q) hi
    rw [Nat.lor_eq, Nat.shiftRight_eq', Nat.testBit_or, Nat.testBit_shiftRight] at hl
    rw [← hc, hl, hself]

/-- The third through eighth folds, with their exact literal masks. -/
theorem third_stage (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord 4 f) (Nat.shiftRight (compactWord 4 f) 8))
      dmask3_2 = compactWord 8 f := by
  rw [← decoderMask_2]
  simpa [regularMask, decoderMask] using
    (regular_stage 4 (by decide) 32 (by decide) f)

theorem fourth_stage (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord 8 f) (Nat.shiftRight (compactWord 8 f) 16))
      dmask3_3 = compactWord 16 f := by
  rw [← decoderMask_3]
  simpa [regularMask, decoderMask] using
    (regular_stage 8 (by decide) 16 (by decide) f)

theorem fifth_stage (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord 16 f) (Nat.shiftRight (compactWord 16 f) 32))
      dmask3_4 = compactWord 32 f := by
  rw [← decoderMask_4]
  simpa [regularMask, decoderMask] using
    (regular_stage 16 (by decide) 8 (by decide) f)

theorem sixth_stage (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord 32 f) (Nat.shiftRight (compactWord 32 f) 64))
      dmask3_5 = compactWord 64 f := by
  rw [← decoderMask_5]
  simpa [regularMask, decoderMask] using
    (regular_stage 32 (by decide) 4 (by decide) f)

theorem seventh_stage (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord 64 f) (Nat.shiftRight (compactWord 64 f) 128))
      dmask3_6 = compactWord 128 f := by
  rw [← decoderMask_6]
  simpa [regularMask, decoderMask] using
    (regular_stage 64 (by decide) 2 (by decide) f)

theorem eighth_stage (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord 128 f) (Nat.shiftRight (compactWord 128 f) 256))
      dmask3_7 = compactWord 256 f := by
  have hmask : regularMask 128 1 = dmask3_7 := by decide
  rw [← hmask]
  simpa only [regularMask] using
    (regular_stage 128 (by decide) 1 (by decide) f)

/-- The last compact index is the ordinary dense position on the 256 cells. -/
theorem compact_256 (i : Nat) (hi : i < 256) : compact 256 i = i := by
  simp [compact, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]

/-- All eight literal decoder stages recover every dense Boolean cell. -/
theorem decodeQ3_bit (f : Nat → Bool) (i : Nat) (hi : i < 256) :
    (decodeQ3 (compactWord 1 f)).testBit i = f i := by
  have hfold : decodeQ3 (compactWord 1 f) = compactWord 256 f := by
    simp only [decodeQ3, first_stage, second_stage, third_stage, fourth_stage,
      fifth_stage, sixth_stage, seventh_stage, eighth_stage]
  calc
    (decodeQ3 (compactWord 1 f)).testBit i = (compactWord 256 f).testBit i :=
      congrArg (fun z : Nat => z.testBit i) hfold
    _ = (compactWord 256 f).testBit (compact 256 i) :=
      congrArg (fun z : Nat => (compactWord 256 f).testBit z) (compact_256 i hi).symm
    _ = f i := compactWord_at_self 256 (by decide) f i hi

#print axioms compact_next_even
#print axioms compact_next_odd
#print axioms regular_stage
#print axioms eighth_stage
#print axioms decodeQ3_bit

end Q3RegularDecoder
