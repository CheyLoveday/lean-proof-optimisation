import Q3MaskedStep
import Bridge

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3Initializer

open DeepReviewLocal
open FusedH3
open Q3
open Q3Decoder
open Q3MaskedStep
open R110CoupledCarryProbe

/-- The 32-bit mixer output by its cell index. -/
def mixerRow (seed : Nat) (i : Nat) : Bool :=
  (caMix32 (seed + (i + 1) * Trial.K)).testBit 31

/-- The exact Boolean function enumerated by `Spec.initRowFor`. -/
def initialRow (seed : Nat) (i : Nat) : Bool :=
  if i = 0 then true
  else if i = 1 then false
  else mixerRow seed i

/-- The fixed first two cells over an arbitrary Boolean row. -/
def fixedRow (row : Nat → Bool) (i : Nat) : Bool :=
  if i = 0 then true
  else if i = 1 then false
  else row i

/-- The recorded q3 mixer is the canonical final 64-bit-lane mixer. -/
theorem q3_rawMixed_eq_finalMixed (seed : Nat) :
    rawMixed seed = R110P256.finalMixed (R110P256.packedX seed 0) := by
  exact FusedH3.rawMixed_eq_finalMixed seed

/-- A selected q3 mixer bit is literally the requested `Spec.caMix32` bit. -/
theorem mixer_cell (seed : Nat) (hs : seed < 2 ^ 32) (i : Nat) (hi : i < 256) :
    (rawMixed seed).testBit (64 * i + 31) =
      (caMix32 (seed + (i + 1) * Trial.K)).testBit 31 := by
  rw [q3_rawMixed_eq_finalMixed]
  have h := R110P256.mixedIso_testBit_lane seed 0 i 0 hs (by decide) hi (by decide)
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    R110P256.laneRep_testBit_lane i 0 hi (by decide)] at h
  simp only [decide_true, Bool.and_true, Nat.add_zero, Nat.zero_add, if_true] at h
  rw [show 31 + 64 * i = 64 * i + 31 by omega] at h
  exact h

/-- A represented cell of a sparse q3 word. -/
theorem packed_cell (row : Nat → Bool) (i : Nat) (hi : i < 256) :
    (sparseSum (fun j => 3 * j) (bitCoeff row) 256).testBit (3 * i) = row i := by
  apply bool_eq_of_true_iff
  rw [Q3.packed_testBit]
  constructor
  · rintro ⟨j, hj, heq, hf⟩
    have hji : j = i := by omega
    simpa [hji] using hf
  · intro hf
    exact ⟨i, hi, rfl, hf⟩

/-- A position outside the cell-residue class is not represented. -/
theorem packed_off_phase (row : Nat → Bool) (i r : Nat) (hr : 0 < r) (hr3 : r < 3) :
    (sparseSum (fun j => 3 * j) (bitCoeff row) 256).testBit (3 * i + r) = false := by
  cases hb : (sparseSum (fun j => 3 * j) (bitCoeff row) 256).testBit (3 * i + r) with
  | false => rfl
  | true =>
    exfalso
    rcases (Q3.packed_testBit row (3 * i + r)).1 hb with ⟨j, hj, heq, hf⟩
    omega

/-- A sparse word has no cells beyond its declared 256 indices. -/
theorem packed_outside (row : Nat → Bool) (i r : Nat) (hi : 256 ≤ i) (hr : r < 3) :
    (sparseSum (fun j => 3 * j) (bitCoeff row) 256).testBit (3 * i + r) = false := by
  cases hb : (sparseSum (fun j => 3 * j) (bitCoeff row) 256).testBit (3 * i + r) with
  | false => rfl
  | true =>
    exfalso
    rcases (Q3.packed_testBit row (3 * i + r)).1 hb with ⟨j, hj, heq, hf⟩
    omega

/-- A q3 compact word has the literal base-eight sparse representation. -/
theorem compact_one_sparse (row : Nat → Bool) :
    compactWord 1 row = sparseSum (fun j => 3 * j) (bitCoeff row) 256 := by
  unfold compactWord
  apply sparseSum_congr
  · intro i hi
    exact compact_one i
  · intro i hi
    rfl

/-- Congruence of the two low-cell overwrites on the represented input cells. -/
theorem compact_fixed_congr (row other : Nat → Bool)
    (heq : ∀ i, i < 256 → row i = other i) :
    compactWord 1 (fixedRow row) = compactWord 1 (fixedRow other) := by
  rw [compact_one_sparse, compact_one_sparse]
  apply sparseSum_congr
  · intro i hi
    rfl
  · intro i hi
    unfold bitCoeff fixedRow
    by_cases hi0 : i = 0
    · simp [hi0]
    · by_cases hi1 : i = 1
      · simp [hi1]
      · simp [hi0, hi1, heq i hi]

/-- At cell positions, the fixed-cell overwrite either clears a bit, sets the
zero bit, or leaves its represented source bit intact. -/
theorem fixed_cell (row : Nat → Bool) (i : Nat) (hi : i < 256) :
    (Nat.lor 1 (Nat.land out3
      (sparseSum (fun j => 3 * j) (bitCoeff row) 256))).testBit (3 * i) = fixedRow row i := by
  by_cases hi0 : i = 0
  · subst i
    simp [Nat.lor_eq, fixedRow]
  · by_cases hi1 : i = 1
    · subst i
      have hout : out3.testBit 3 = false := by
        cases hb : out3.testBit 3 with
        | false => rfl
        | true =>
          exfalso
          rcases (Q3.out3_testBit 3).1 hb with ⟨j, hj, heq⟩
          omega
      simp [Nat.lor_eq, Nat.testBit_or, Nat.land_eq, Nat.testBit_and,
        one_testBit, hout, fixedRow]
    · have hi2 : 2 ≤ i := by omega
      have hout : out3.testBit (3 * i) = true := by
        apply (Q3.out3_testBit (3 * i)).2
        exact ⟨i - 2, by omega, by omega⟩
      rw [Nat.lor_eq, Nat.testBit_or, Nat.land_eq, Nat.testBit_and,
        one_testBit, hout]
      simp only [fixedRow, if_neg hi0, if_neg hi1]
      rw [packed_cell row i hi]
      simp [show ¬3 * i = 0 by omega]

/-- The result at both other residue positions in a cell is zero. -/
theorem fixed_off_phase (row : Nat → Bool) (i r : Nat) (hr : r = 1 ∨ r = 2) :
    (Nat.lor 1 (Nat.land out3
      (sparseSum (fun j => 3 * j) (bitCoeff row) 256))).testBit (3 * i + r) = false := by
  have hout : out3.testBit (3 * i + r) = false := by
    cases hb : out3.testBit (3 * i + r) with
    | false => rfl
    | true =>
      exfalso
      rcases (Q3.out3_testBit (3 * i + r)).1 hb with ⟨j, hj, heq⟩
      omega
  have hpos : 3 * i + r ≠ 0 := by omega
  rw [Nat.lor_eq, Nat.testBit_or, Nat.land_eq, Nat.testBit_and,
    hout, FusedH3.one_testBit]
  simp only [decide_eq_false hpos, Bool.false_and, Bool.or_false]

/-- No fixed-cell output survives above the represented 256 cells. -/
theorem fixed_outside (row : Nat → Bool) (i r : Nat) (hi : 256 ≤ i) (hr : r < 3) :
    (Nat.lor 1 (Nat.land out3
      (sparseSum (fun j => 3 * j) (bitCoeff row) 256))).testBit (3 * i + r) = false := by
  have hout : out3.testBit (3 * i + r) = false := by
    cases hb : out3.testBit (3 * i + r) with
    | false => rfl
    | true =>
      exfalso
      rcases (Q3.out3_testBit (3 * i + r)).1 hb with ⟨j, hj, heq⟩
      omega
  have hpos : 3 * i + r ≠ 0 := by omega
  rw [Nat.lor_eq, Nat.testBit_or, Nat.land_eq, Nat.testBit_and,
    hout, FusedH3.one_testBit]
  simp only [decide_eq_false hpos, Bool.false_and, Bool.or_false]

/-- The complete q3 low-cell overwrite, for an arbitrary Boolean source row. -/
theorem fixed_packed (row : Nat → Bool) :
    Nat.lor 1 (Nat.land out3
      (sparseSum (fun j => 3 * j) (bitCoeff row) 256)) =
        compactWord 1 (fixedRow row) := by
  apply Nat.eq_of_testBit_eq
  intro p
  have hr : p % 3 < 3 := Nat.mod_lt p (by decide)
  have hsplit : p = 3 * (p / 3) + p % 3 := by
    have hdec := Nat.div_add_mod p 3
    omega
  rw [compact_one_sparse]
  rw [hsplit]
  by_cases hi : p / 3 < 256
  · have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hcases with hzero | hone | htwo
    · rw [hzero, Nat.add_zero]
      exact (fixed_cell row (p / 3) hi).trans (packed_cell (fixedRow row) (p / 3) hi).symm
    · rw [fixed_off_phase row (p / 3) (p % 3) (by omega),
        packed_off_phase (fixedRow row) (p / 3) (p % 3) (by omega) hr]
    · rw [fixed_off_phase row (p / 3) (p % 3) (by omega),
        packed_off_phase (fixedRow row) (p / 3) (p % 3) (by omega) hr]
  · have hi' : 256 ≤ p / 3 := Nat.le_of_not_gt hi
    rw [fixed_outside row (p / 3) (p % 3) hi' hr,
      packed_outside (fixedRow row) (p / 3) (p % 3) hi' hr]

/-- The complete primitive q3 initializer, before decoding, is its compact
Boolean row before replacing the mixer bits by their `Spec` formula. -/
theorem initQ3_packed (seed : Nat) :
    initQ3 seed = compactWord 1 (fixedRow (fun i => (rawMixed seed).testBit (64 * i + 31))) := by
  unfold initQ3
  dsimp only
  change Nat.lor (Nat.land (Nat.shiftRight (Nat.mul
    (Nat.land (Nat.shiftRight (Nat.mul (Nat.land (rawMixed seed) plane31) a3) 3874) m3)
      c3) 11712) out3) 1 = _
  change Nat.lor (Nat.land (Nat.shiftRight
    ((Nat.land (Nat.shiftRight (Nat.land (rawMixed seed) plane31 * a3) 3874) m3) * c3)
    11712) out3) 1 = _
  rw [Q3.fused_packed_extraction]
  simp only [Nat.land_eq, Nat.lor_eq, Nat.and_comm, Nat.or_comm]
  exact fixed_packed _

/-- Replacing the actual raw mixer bits by the matching `Spec` formula keeps
all 256 represented coefficients fixed, including the two overwritten cells. -/
theorem initQ3_of_mixer (seed : Nat) (hs : seed < 2 ^ 32) :
    initQ3 seed = compactWord 1 (fixedRow (fun i => (caMix32 (seed + (i + 1) * Trial.K)).testBit 31)) := by
  rw [initQ3_packed]
  exact compact_fixed_congr _ _ (fun i hi => mixer_cell seed hs i hi)

/-- The compact initializer has exactly the function enumerated by `Spec.initRowFor`. -/
theorem initQ3_correct (seed : Nat) (hs : seed < 2 ^ 32) :
    initQ3 seed = compactWord 1 (initialRow seed) := by
  rw [initQ3_of_mixer seed hs]
  unfold fixedRow initialRow
  rfl

/-- The dense `R110P256.word` encoding of a finite function is `Spec.encodeRow`
of its finite list, including the actual recursor conventions. -/
theorem encodeRow_mapped_range (n : Nat) (f : Nat → Bool) :
    encodeRow ((List.range n).map f) = R110P256.wordN n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    change encodeRow ((List.range k).map f ++ [f k]) = R110P256.wordN (k + 1) f
    rw [Submission.encodeRow_snoc,
      List.length_map, List.length_range, ih, R110P256.wordN_succ, Nat.mul_comm]

/-- The final decoded initializer is exactly the `Spec` initial row. -/
theorem decodeQ3_initQ3_correct (seed : Nat) (hs : seed < 2 ^ 32) :
    decodeQ3 (initQ3 seed) = encodeRow (initRowFor seed) := by
  rw [initQ3_correct seed hs, Q3RegularDecoder.decodeQ3_eq_word]
  unfold initRowFor ruleWidth
  change R110P256.word (initialRow seed) = encodeRow ((List.range 256).map (initialRow seed))
  rw [encodeRow_mapped_range]
  exact R110P256.word_eq_wordN (initialRow seed)

/-- The actual packed-input specialization needs no separate seed hypothesis:
`caSeed` already truncates to the mixer proof's 32-bit range. -/
theorem decodeQ3_initQ3_caSeed (n : Nat) :
    decodeQ3 (initQ3 (caSeed n)) = encodeRow (initRowFor (caSeed n)) :=
  decodeQ3_initQ3_correct (caSeed n) (Submission.BatchProof.caSeed_lt_two_pow32 n)

#print axioms mixer_cell
#print axioms fixed_packed
#print axioms initQ3_correct
#print axioms decodeQ3_initQ3_correct
#print axioms decodeQ3_initQ3_caSeed

end Q3Initializer
