import Products

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace FusedH3

open R110Mul2Probe

theorem m3_testBit (p : Nat) : m3.testBit p = true ↔
    ∃ s : Nat, s < 256 ∧ byteBlockExponent s = p := by
  rw [m3_eq]
  exact sparseSum_ones_testBit byteBlockExponent 256
    (fun a b ha hb => byteBlockExponent_injective ha hb) p

theorem product_testBit (f : Nat → Bool) (p : Nat) :
    (sparseSum productCoord (fun k => bitCoeff f (k % 256)) 2048).testBit p = true ↔
      ∃ k : Nat, k < 2048 ∧ productCoord k = p ∧ f (k % 256) = true :=
  by
    apply sparseSum_bool_testBit
    intro a b ha hb heq
    exact productCoord_injective ha hb heq

theorem byteBlock_testBit (f : Nat → Bool) (p : Nat) :
    (sparseSum byteBlockExponent (bitCoeff f) 256).testBit p = true ↔
      ∃ s : Nat, s < 256 ∧ byteBlockExponent s = p ∧ f s = true :=
  sparseSum_bool_testBit byteBlockExponent f 256
    (fun _a _b ha hb => byteBlockExponent_injective ha hb) p

theorem second_product_testBit (f : Nat → Bool) (p : Nat) :
    (sparseSum secondCoord (fun k => bitCoeff f (k % 256)) 8192).testBit p = true ↔
      ∃ k : Nat, k < 8192 ∧ secondCoord k = p ∧ f (k % 256) = true :=
  by
    apply sparseSum_bool_testBit
    intro a b ha hb heq
    exact secondCoord_injective ha hb heq

theorem denseWord_testBit (f : Nat → Bool) (p : Nat) :
    (sparseSum id (bitCoeff f) 256).testBit p = true ↔
      ∃ s : Nat, s < 256 ∧ id s = p ∧ f s = true := by
  apply sparseSum_bool_testBit
  intro a b _ _ heq
  exact heq

/-- The gcd/tail calculation selects source `8*g+r` at multiplier `7-r`. -/
theorem first_geometry {s k : Nat} (hs : s < 256) (hk : k < 2048)
    (heq : productCoord k = 441 + byteBlockExponent s) : k % 256 = s := by
  have hsdec := Nat.div_add_mod s 8
  have hkdec := Nat.div_add_mod k 256
  have hmod := congrArg (fun n : Nat => n % 64) heq
  unfold productCoord byteBlockExponent at heq hmod
  omega

/-- After the final shift, only the anti-diagonal `g+j=31` survives. -/
theorem second_geometry {p k : Nat} (hp : p < 256) (hk : k < 8192)
    (heq : secondCoord k = 15624 + p) : k % 256 = p := by
  have hkbound : k < 8192 := hk
  have hsdec := Nat.div_add_mod (k % 256) 8
  have hpdec := Nat.div_add_mod p 8
  have hkdec := Nat.div_add_mod k 256
  have hmod := congrArg (fun n : Nat => n % 8) heq
  unfold secondCoord byteBlockExponent at heq hmod
  have hsum : k % 256 / 8 + k / 256 = 31 := by omega
  omega

theorem first_stage_supported_iff (f : Nat → Bool) (p : Nat) :
    (m3.testBit p = true ∧
      (sparseSum productCoord (fun k => bitCoeff f (k % 256)) 2048).testBit
        (441 + p) = true) ↔
      (sparseSum byteBlockExponent (bitCoeff f) 256).testBit p = true := by
  constructor
  · rintro ⟨hm, hp⟩
    rcases (m3_testBit p).1 hm with ⟨s, hs, hse⟩
    rcases (product_testBit f (441 + p)).1 hp with ⟨k, hk, hke, hkf⟩
    rw [← hse] at hke
    have hks := first_geometry hs hk hke
    exact (byteBlock_testBit f p).2 ⟨k % 256, Nat.mod_lt _ (by decide),
      hks ▸ hse, hkf⟩
  · intro hp
    rcases (byteBlock_testBit f p).1 hp with ⟨s, hs, hse, hsf⟩
    constructor
    · exact (m3_testBit p).2 ⟨s, hs, hse⟩
    · have hk : s + 256 * (7 - s % 8) < 2048 := by
        have hsdec := Nat.div_add_mod s 8
        omega
      have hgrid := grid_index 256 s (7 - s % 8) hs
      have hex : productCoord (s + 256 * (7 - s % 8)) = 441 + byteBlockExponent s := by
        unfold productCoord byteBlockExponent
        rw [show s + 256 * (7 - s % 8) = s + 256 * (7 - s % 8) by rfl]
        have hsdec := Nat.div_add_mod s 8
        change 64 * ((s + 256 * (7 - s % 8)) % 256) +
          63 * ((s + 256 * (7 - s % 8)) / 256) = _
        rw [show (s + 256 * (7 - s % 8)) / 256 = 7 - s % 8 from hgrid.2,
          show (s + 256 * (7 - s % 8)) % 256 = s from hgrid.1]
        omega
      exact (product_testBit f (441 + p)).2
        ⟨s + 256 * (7 - s % 8), hk, by rw [hex, hse], by simpa only [hgrid.1] using hsf⟩

theorem second_stage_supported_iff (f : Nat → Bool) (p : Nat) (hp : p < 256) :
    (sparseSum secondCoord (fun k => bitCoeff f (k % 256)) 8192).testBit
      (15624 + p) = true ↔
      (sparseSum id (bitCoeff f) 256).testBit p = true := by
  constructor
  · intro h
    rcases (second_product_testBit f (15624 + p)).1 h with ⟨k, hk, hke, hkf⟩
    have hks := second_geometry hp hk hke
    exact (denseWord_testBit f p).2 ⟨k % 256, Nat.mod_lt _ (by decide), by simpa using hks, hkf⟩
  · intro h
    rcases (denseWord_testBit f p).1 h with ⟨s, hs, hse, hsf⟩
    have hsp : s = p := hse
    subst s
    have hk : p + 256 * (31 - p / 8) < 8192 := by omega
    have hgrid := grid_index 256 p (31 - p / 8) hp
    have hex : secondCoord (p + 256 * (31 - p / 8)) = 15624 + p := by
      unfold secondCoord byteBlockExponent
      change 512 * ((p + 256 * (31 - p / 8)) % 256 / 8) +
          (p + 256 * (31 - p / 8)) % 256 % 8 +
          504 * ((p + 256 * (31 - p / 8)) / 256) = _
      rw [show (p + 256 * (31 - p / 8)) / 256 = 31 - p / 8 from hgrid.2,
        show (p + 256 * (31 - p / 8)) % 256 = p from hgrid.1]
      have hpdec := Nat.div_add_mod p 8
      omega
    exact (second_product_testBit f (15624 + p)).2
      ⟨p + 256 * (31 - p / 8), hk, hex, by simpa only [hgrid.1] using hsf⟩

/-- The first multiplication and 512-stride byte mask are exactly a
byte-block rearrangement of the sparse input. -/
theorem first_extraction (f : Nat → Bool) :
    Nat.land (Nat.shiftRight (R110P256.iso f * a3) 441) m3 =
      sparseSum byteBlockExponent (bitCoeff f) 256 := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply bool_eq_of_true_iff
  rw [Nat.land_eq, Nat.shiftRight_eq', Nat.testBit_and,
    Nat.testBit_shiftRight, Bool.and_eq_true, first_product_eq]
  simpa only [and_comm] using first_stage_supported_iff f p

/-- The second multiplication and final shift are exactly the dense word. -/
theorem second_extraction (f : Nat → Bool) :
    Nat.land (Nat.shiftRight (sparseSum byteBlockExponent (bitCoeff f) 256 * c3) 15624)
      outputMask = R110P256.word f := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [word_eq_sparseSum]
  apply bool_eq_of_true_iff
  by_cases hp : p < 256
  · have hm : outputMask.testBit p = true := by
      rw [outputMask_eq, Nat.testBit_two_pow_sub_one]
      simp [hp]
    rw [Nat.land_eq, Nat.shiftRight_eq', Nat.testBit_and,
      Nat.testBit_shiftRight, hm, Bool.and_true, second_product_eq]
    exact second_stage_supported_iff f p hp
  · have hmask : outputMask.testBit p = false := by
      rw [outputMask_eq, Nat.testBit_two_pow_sub_one]
      simp [hp]
    have hdense : (sparseSum id (bitCoeff f) 256).testBit p = false := by
      cases h : (sparseSum id (bitCoeff f) 256).testBit p with
      | false => rfl
      | true =>
        exfalso
        rcases (denseWord_testBit f p).1 h with ⟨s, hs, hse, _⟩
        have hsp : s = p := hse
        have hpbound : p < 256 := by omega
        exact hp hpbound
    rw [Nat.land_eq, Nat.shiftRight_eq', Nat.testBit_and,
      Nat.testBit_shiftRight, hmask, Bool.and_false, hdense]

/-- The complete non-fused two-multiply gather. -/
theorem gatherH3_iso (f : Nat → Bool) : gatherH3 (R110P256.iso f) = R110P256.word f := by
  have hfirst := first_extraction f
  have hsecond := second_extraction f
  simp only [Nat.land_eq, Nat.shiftRight_eq'] at hfirst hsecond
  simp only [gatherH3, Nat.land_eq, Nat.shiftRight_eq', Nat.mul_eq]
  rw [hfirst, hsecond]

#print axioms first_extraction
#print axioms second_extraction
#print axioms gatherH3_iso

end FusedH3
