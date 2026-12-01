import Q3Extraction

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3Decoder

open R110CoupledCarryProbe
open FusedH3

/-- Coordinates of a repeated block of `width` live bits in `stride` slots. -/
def blockCoord (stride width index : Nat) : Nat :=
  stride * (index / width) + index % width

theorem blockCoord_injective (stride width count ia ib : Nat)
    (_hs : 0 < stride) (hw : 0 < width) (hws : width ≤ stride)
    (ha : ia < count * width) (hb : ib < count * width)
    (heq : blockCoord stride width ia = blockCoord stride width ib) : ia = ib := by
  have haq : ia / width < count := by
    apply Nat.div_lt_of_lt_mul
    simpa [Nat.mul_comm] using ha
  have hbq : ib / width < count := by
    apply Nat.div_lt_of_lt_mul
    simpa [Nat.mul_comm] using hb
  have ha' := Nat.div_add_mod ia width
  have hb' := Nat.div_add_mod ib width
  have hiw : ia % width < width := Nat.mod_lt _ hw
  have hjw : ib % width < width := Nat.mod_lt _ hw
  unfold blockCoord at heq
  rcases Nat.lt_trichotomy (ia / width) (ib / width) with hlt | hequal | hgt
  · have hm : stride * (ia / width + 1) ≤ stride * (ib / width) := by
      calc
        stride * (ia / width + 1) = (ia / width + 1) * stride := Nat.mul_comm _ _
        _ ≤ (ib / width) * stride := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hlt)
        _ = stride * (ib / width) := Nat.mul_comm _ _
    have hsum : stride * (ia / width) + ia % width < stride * (ib / width) + ib % width := by
      calc
        stride * (ia / width) + ia % width < stride * (ia / width) + stride :=
          Nat.add_lt_add_left (by omega) _
        _ = stride * (ia / width + 1) := (Nat.mul_succ _ _).symm
        _ ≤ stride * (ib / width) := hm
        _ ≤ stride * (ib / width) + ib % width := by omega
    exact (Nat.ne_of_lt hsum heq).elim
  · rw [hequal] at heq
    have hrir : ia % width = ib % width := Nat.add_left_cancel heq
    rw [hequal, hrir] at ha'
    exact ha'.symm.trans hb'
  · have hm : stride * (ib / width + 1) ≤ stride * (ia / width) := by
      calc
        stride * (ib / width + 1) = (ib / width + 1) * stride := Nat.mul_comm _ _
        _ ≤ (ia / width) * stride := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hgt)
        _ = stride * (ia / width) := Nat.mul_comm _ _
    have hsum : stride * (ib / width) + ib % width < stride * (ia / width) + ia % width := by
      calc
        stride * (ib / width) + ib % width < stride * (ib / width) + stride :=
          Nat.add_lt_add_left (by omega) _
        _ = stride * (ib / width + 1) := (Nat.mul_succ _ _).symm
        _ ≤ stride * (ia / width) := hm
        _ ≤ stride * (ia / width) + ia % width := by omega
    exact ((Nat.ne_of_lt hsum) heq.symm).elim

/-- A block-shaped mask, expressed as a sparse sum of bit positions. -/
def blockMask (stride width count : Nat) : Nat :=
  sparseSum (blockCoord stride width) (fun _ => 1) (count * width)

theorem blockMask_testBit (stride width count p : Nat)
    (hs : 0 < stride) (hw : 0 < width) (hws : width ≤ stride) :
    (blockMask stride width count).testBit p = true ↔
      ∃ q, q < count ∧ ∃ r, r < width ∧ stride * q + r = p := by
  rw [blockMask]
  rw [sparseSum_ones_testBit (blockCoord stride width) (count * width) ?_ p]
  · constructor
    · rintro ⟨i, hi, hpe⟩
      refine ⟨i / width, ?_, i % width, Nat.mod_lt _ hw, ?_⟩
      · apply Nat.div_lt_of_lt_mul
        simpa [Nat.mul_comm] using hi
      · exact hpe
    · rintro ⟨q, hq, r, hr, hpe⟩
      have hg := grid_index width r q hr
      have hbound : r + width * q < count * width := by
        have hm : width * (q + 1) ≤ width * count := by
          calc
            width * (q + 1) = (q + 1) * width := Nat.mul_comm _ _
            _ ≤ count * width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hq)
            _ = width * count := Nat.mul_comm _ _
        calc
          r + width * q < width * q + width := by omega
          _ = width * (q + 1) := (Nat.mul_succ width q).symm
          _ ≤ width * count := hm
          _ = count * width := Nat.mul_comm _ _
      refine ⟨r + width * q, hbound, ?_⟩
      unfold blockCoord
      rw [hg.1, hg.2]
      exact hpe
  · intro a b ha hb heq
    exact blockCoord_injective stride width count a b hs hw hws ha hb heq

/-- The actual decoder-mask family. The last stage is a dense 256-bit mask. -/
def decoderMask (k : Nat) : Nat :=
  if k < 7 then blockMask (6 * 2 ^ k) (2 ^ (k + 1)) (2 ^ (7 - k))
  else 2 ^ 256 - 1

theorem decoderMask_0 : decoderMask 0 = dmask3_0 := by decide
theorem decoderMask_1 : decoderMask 1 = dmask3_1 := by decide
theorem decoderMask_2 : decoderMask 2 = dmask3_2 := by decide
theorem decoderMask_3 : decoderMask 3 = dmask3_3 := by decide
theorem decoderMask_4 : decoderMask 4 = dmask3_4 := by decide
theorem decoderMask_5 : decoderMask 5 = dmask3_5 := by decide
theorem decoderMask_6 : decoderMask 6 = dmask3_6 := by decide
theorem decoderMask_7 : decoderMask 7 = dmask3_7 := by decide

/-- The coordinate map after a decoder prefix uses `n = 2^(k-1)`. -/
def compact (n i : Nat) : Nat := i % n + 3 * n * (i / n)

theorem compact_mod (n i : Nat) (hn : 0 < n) : compact n i % (3 * n) = i % n := by
  unfold compact
  have hsmall : i % n < 3 * n := by
    have hpos : 0 < 3 * n := Nat.mul_pos (by decide) hn
    have hir : i % n < n := Nat.mod_lt _ hn
    omega
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

theorem compact_div (n i : Nat) (hn : 0 < n) : compact n i / (3 * n) = i / n := by
  unfold compact
  have hpos : 0 < 3 * n := Nat.mul_pos (by decide) hn
  have hsmall : i % n < 3 * n := by
    have hir : i % n < n := Nat.mod_lt _ hn
    omega
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hsmall, Nat.zero_add]

theorem compact_injective (n a b : Nat) (hn : 0 < n) (heq : compact n a = compact n b) : a = b := by
  have hi := Nat.div_add_mod a n
  have hj := Nat.div_add_mod b n
  have hrem := congrArg (fun x : Nat => x % (3 * n)) heq
  have hq := congrArg (fun y => y / (3 * n)) heq
  rw [compact_mod n a hn, compact_mod n b hn] at hrem
  rw [compact_div n a hn, compact_div n b hn] at hq
  rw [← hi, ← hj, hrem, hq]

/-- A complete list of 256 compact values. -/
def compactWord (n : Nat) (f : Nat → Bool) : Nat :=
  sparseSum (compact n) (bitCoeff f) 256

theorem compactWord_testBit (n : Nat) (hn : 0 < n) (f : Nat → Bool) (p : Nat) :
    (compactWord n f).testBit p = true ↔
      ∃ i, i < 256 ∧ compact n i = p ∧ f i = true := by
  unfold compactWord
  apply sparseSum_bool_testBit
  intro a b _ _ heq
  exact compact_injective n a b hn heq

theorem compactWord_at_self (n : Nat) (hn : 0 < n) (f : Nat → Bool) (i : Nat)
    (hi : i < 256) : (compactWord n f).testBit (compact n i) = f i := by
  have hiff : (compactWord n f).testBit (compact n i) = true ↔ f i = true := by
    constructor
    · intro h
      rcases (compactWord_testBit n hn f (compact n i)).1 h with ⟨j, hj, hje, hfj⟩
      have hji : j = i := compact_injective n j i hn hje
      rw [hji] at hfj
      exact hfj
    · intro hf
      exact (compactWord_testBit n hn f (compact n i)).2 ⟨i, hi, rfl, hf⟩
  exact bool_eq_of_true_iff hiff

theorem compact_one (i : Nat) : compact 1 i = 3 * i := by
  have hbit : i % 1 = 0 := Nat.mod_one i
  have hdiv : i / 1 = i := Nat.div_one i
  unfold compact
  rw [hbit, hdiv]
  simp

theorem first_mask_preserved (i : Nat) (hi : i < 256) : (dmask3_0).testBit (compact 2 i) = true := by
  rw [← decoderMask_0]
  simp only [decoderMask]
  apply (blockMask_testBit 6 2 128 (compact 2 i) (by decide) (by decide) (by decide)).2
  refine ⟨i / 2, by omega, i % 2, Nat.mod_lt _ (by decide), ?_⟩
  simp only [compact]
  omega

/-- Explicit Boolean bit semantics of the first decoder fold. -/
theorem first_stage_point (f : Nat → Bool) (i : Nat) (hi : i < 256) :
    (Nat.lor (compactWord 1 f) (Nat.shiftRight (compactWord 1 f) 2)).testBit
      (compact 2 i) = f i := by
  have hdec := Nat.div_add_mod i 2
  have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rw [Nat.lor_eq, Nat.shiftRight_eq', Nat.testBit_or, Nat.testBit_shiftRight]
  cases hpar with
  | inl he =>
    have hkeep : compact 2 i = compact 1 i := by
      simp only [compact, Nat.mod_one, Nat.div_one]
      omega
    have hc : compact 2 i = 6 * (i / 2) := by
      rw [hkeep, compact_one]
      omega
    have hvalue : (compactWord 1 f).testBit (compact 2 i) = f i := by
      rw [hkeep]
      exact compactWord_at_self 1 (by decide) f i hi
    have hother : (compactWord 1 f).testBit (2 + compact 2 i) = false := by
      cases hb : (compactWord 1 f).testBit (2 + compact 2 i) with
      | false => rfl
      | true =>
        exfalso
        rcases (compactWord_testBit 1 (by decide) f (2 + compact 2 i)).1 hb with
          ⟨j, hj, hje, hfj⟩
        have hm := congrArg (fun z : Nat => z % 3) hje
        rw [compact_one, hc] at hm
        omega
    simp [hvalue, hother]
  | inr ho =>
    have hsource : compact 1 i = 2 + compact 2 i := by
      simp only [compact, Nat.mod_one, Nat.div_one]
      omega
    have hc : compact 2 i = 1 + 6 * (i / 2) := by
      unfold compact
      omega
    have hvalue : (compactWord 1 f).testBit (2 + compact 2 i) = f i := by
      rw [← hsource]
      exact compactWord_at_self 1 (by decide) f i hi
    have hother : (compactWord 1 f).testBit (compact 2 i) = false := by
      cases hb : (compactWord 1 f).testBit (compact 2 i) with
      | false => rfl
      | true =>
        exfalso
        rcases (compactWord_testBit 1 (by decide) f (compact 2 i)).1 hb with
          ⟨j, hj, hje, hfj⟩
        have hm := congrArg (fun z : Nat => z % 3) hje
        rw [compact_one, hc] at hm
        omega
    simp [hvalue, hother]

/-- The first decoder fold, including its exact mask, is precisely the
next compact-index representation. -/
theorem first_stage (f : Nat → Bool) :
    Nat.land (Nat.lor (compactWord 1 f) (Nat.shiftRight (compactWord 1 f) 2)) dmask3_0 =
      compactWord 2 f := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [Nat.land_eq, Nat.lor_eq, Nat.shiftRight_eq',
    Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
  cases hm : dmask3_0.testBit p with
  | false =>
    simp only [Bool.and_false]
    cases hp : (compactWord 2 f).testBit p with
    | false => rfl
    | true =>
      exfalso
      rcases (compactWord_testBit 2 (by decide) f p).1 hp with ⟨i, hi, hie, hf⟩
      have hm_i := first_mask_preserved i hi
      rw [hie] at hm_i
      simp [hm] at hm_i
  | true =>
    simp only [Bool.and_true]
    rcases (blockMask_testBit 6 2 128 p (by decide) (by decide) (by decide)).1
      (by simpa [← decoderMask_0, decoderMask] using hm) with ⟨q, hq, r, hr, hpe⟩
    have hg := grid_index 2 r q hr
    have hi : r + 2 * q < 256 := by omega
    have hc : compact 2 (r + 2 * q) = p := by
      change (r + 2 * q) % 2 + 3 * 2 * ((r + 2 * q) / 2) = p
      rw [hg.1, hg.2]
      omega
    have hl := first_stage_point f (r + 2 * q) hi
    have hr := compactWord_at_self 2 (by decide) f (r + 2 * q) hi
    rw [Nat.lor_eq, Nat.shiftRight_eq', Nat.testBit_or, Nat.testBit_shiftRight] at hl
    rw [← hc, hl, hr]

#print axioms first_stage
#print axioms compactWord_at_self
#print axioms compact_injective

end Q3Decoder
