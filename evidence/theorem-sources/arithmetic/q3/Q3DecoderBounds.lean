import Q3RegularFold

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3RegularDecoder

open R110CoupledCarryProbe
open FusedH3
open Q3Decoder

/-- The first seven decoder folds, leaving the actual final dense mask in place. -/
def beforeFinalDecode (x : Nat) : Nat :=
  let x := Nat.land (Nat.lor x (Nat.shiftRight x 2)) dmask3_0
  let x := Nat.land (Nat.lor x (Nat.shiftRight x 4)) dmask3_1
  let x := Nat.land (Nat.lor x (Nat.shiftRight x 8)) dmask3_2
  let x := Nat.land (Nat.lor x (Nat.shiftRight x 16)) dmask3_3
  let x := Nat.land (Nat.lor x (Nat.shiftRight x 32)) dmask3_4
  let x := Nat.land (Nat.lor x (Nat.shiftRight x 64)) dmask3_5
  Nat.land (Nat.lor x (Nat.shiftRight x 128)) dmask3_6

/-- `decodeQ3` retains its primitive final `land` operation. -/
theorem decodeQ3_final_mask (x : Nat) : ∃ y : Nat,
    decodeQ3 x = Nat.land (Nat.lor y (Nat.shiftRight y 256)) dmask3_7 := by
  exact ⟨beforeFinalDecode x, rfl⟩

/-- The dense final mask bounds the complete decoder output, on any raw input. -/
theorem decodeQ3_lt_256 (x : Nat) : decodeQ3 x < 2 ^ 256 := by
  rcases decodeQ3_final_mask x with ⟨y, hy⟩
  rw [hy, Nat.land_eq, show dmask3_7 = 2 ^ 256 - 1 by decide]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_one_lt (by decide))

/-- The last compact word is also bounded by 256 bits with no unrepresented
high bits left outside the natural-number equality. -/
theorem compactWord256_lt (f : Nat → Bool) : compactWord 256 f < 2 ^ 256 := by
  have hmask : Nat.land (compactWord 256 f) (2 ^ 256 - 1) = compactWord 256 f := by
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.land_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 256
    · rw [decide_eq_true hp, Bool.and_true]
    · rw [decide_eq_false hp, Bool.and_false]
      cases hb : (compactWord 256 f).testBit p with
      | false => rfl
      | true =>
        exfalso
        rcases (compactWord_testBit 256 (by decide) f p).1 hb with ⟨i, hi, hp, hf⟩
        rw [compact_256 i hi] at hp
        omega
  have hbound : Nat.land (compactWord 256 f) (2 ^ 256 - 1) ≤ 2 ^ 256 - 1 :=
    Nat.and_le_right
  rw [hmask] at hbound
  exact Nat.lt_of_le_of_lt hbound (Nat.sub_one_lt (by decide))

/-- The last compact word agrees with the dense word used by the existing
positive Rule 110 bridge. -/
theorem compactWord_eq_word (f : Nat → Bool) : compactWord 256 f = R110P256.word f := by
  rw [FusedH3.word_eq_sparseSum]
  unfold compactWord
  apply sparseSum_congr <;> intro i hi
  · exact compact_256 i hi
  · rfl

/-- Full natural-number decoder correctness, not just recovery of bits below
256. Both the decoded word and the dense representation are bounded. -/
theorem decodeQ3_eq_word (f : Nat → Bool) :
    decodeQ3 (compactWord 1 f) = R110P256.word f := by
  have hleft := decodeQ3_lt_256 (compactWord 1 f)
  have hright := compactWord256_lt f
  rw [← compactWord_eq_word]
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < 256
  · have hcell : (compactWord 256 f).testBit p = f p := by
      calc
        (compactWord 256 f).testBit p =
            (compactWord 256 f).testBit (compact 256 p) :=
          congrArg (fun z : Nat => (compactWord 256 f).testBit z) (compact_256 p hp).symm
        _ = f p := compactWord_at_self 256 (by decide) f p hp
    rw [hcell, decodeQ3_bit f p hp]
  · have hl : (decodeQ3 (compactWord 1 f)).testBit p = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hleft (Nat.pow_le_pow_right (by omega) (by omega)))
    have hr : (compactWord 256 f).testBit p = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hright (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hl, hr]

#print axioms decodeQ3_lt_256
#print axioms compactWord256_lt
#print axioms compactWord_eq_word
#print axioms decodeQ3_eq_word

end Q3RegularDecoder
