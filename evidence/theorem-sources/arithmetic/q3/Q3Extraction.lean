import Q3Geometry
import Fusion

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3

open R110CoupledCarryProbe
open FusedH3

theorem mask_testBit (p : Nat) : m3.testBit p = true ↔
    ∃ s, s < 256 ∧ byteCoord s = p := by
  rw [m3_eq]
  apply sparseSum_ones_testBit
  intro a b ha hb heq
  exact byteCoord_injective ha hb heq

theorem first_product_testBit (f : Nat → Bool) (p : Nat) :
    (sparseSum firstCoord (fun k => bitCoeff f (k % 256)) 16384).testBit p = true ↔
      ∃ k, k < 16384 ∧ firstCoord k = p ∧ f (k % 256) = true := by
  apply sparseSum_bool_testBit
  intro a b ha hb heq
  exact firstCoord_injective ha hb heq

theorem byte_testBit (f : Nat → Bool) (p : Nat) :
    (sparseSum byteCoord (bitCoeff f) 256).testBit p = true ↔
      ∃ s, s < 256 ∧ byteCoord s = p ∧ f s = true := by
  apply sparseSum_bool_testBit
  intro a b ha hb heq
  exact byteCoord_injective ha hb heq

theorem second_product_testBit (f : Nat → Bool) (p : Nat) :
    (sparseSum secondCoord (fun k => bitCoeff f (k % 256)) 1024).testBit p = true ↔
      ∃ k, k < 1024 ∧ secondCoord k = p ∧ f (k % 256) = true := by
  apply sparseSum_bool_testBit
  intro a b ha hb heq
  exact secondCoord_injective ha hb heq

theorem packed_testBit (f : Nat → Bool) (p : Nat) :
    (sparseSum (fun s => 3 * s) (bitCoeff f) 256).testBit p = true ↔
      ∃ s, s < 256 ∧ 3 * s = p ∧ f s = true := by
  apply sparseSum_bool_testBit
  intro a b _ _ heq
  omega

/-- The unique surviving first-grid term for each dense source cell. -/
theorem first_witness (s : Nat) (hs : s < 256) :
    ∃ k, k < 16384 ∧ firstCoord k = 3843 + byteCoord s ∧ k % 256 = s := by
  let k := s + 256 * (63 - s % 64)
  have hg := grid_index 256 s (63 - s % 64) hs
  have hk : k < 16384 := by
    have hsdec := Nat.div_add_mod s 64
    omega
  refine ⟨k, hk, ?_, ?_⟩
  · unfold firstCoord byteCoord
    change 64 * (k % 256) + 61 * (k / 256) = 3843 +
      (4096 * (s / 64) + 3 * (s % 64))
    rw [hg.1, hg.2]
    have hsdec := Nat.div_add_mod s 64
    omega
  · exact hg.1

theorem first_geometry {s k : Nat} (hs : s < 256) (hk : k < 16384)
    (heq : firstCoord k = 3843 + byteCoord s) : k % 256 = s := by
  rcases first_witness s hs with ⟨c, hc, hce, hcm⟩
  have hkc : k = c := firstCoord_injective hk hc (by rw [heq, hce])
  simpa [hkc] using hcm

/-- Every surviving second-grid term returns to source cell `k % 256`. -/
theorem second_geometry {k p : Nat} (_hk : k < 1024) (hp : p < 768)
    (heq : secondCoord k = 11712 + p) : p = 3 * (k % 256) := by
  have hk256 := Nat.div_add_mod k 256
  have hk64 := Nat.div_add_mod (k % 256) 64
  have hmod := congrArg (fun n : Nat => n % 3) heq
  unfold secondCoord byteCoord at heq hmod
  omega

theorem first_extraction (f : Nat → Bool) :
    Nat.land (Nat.shiftRight (R110P256.iso f * a3) 3843) m3 =
      sparseSum byteCoord (bitCoeff f) 256 := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply bool_eq_of_true_iff
  rw [Nat.land_eq, Nat.shiftRight_eq', Nat.testBit_and,
    Nat.testBit_shiftRight, Bool.and_eq_true, first_product_eq]
  constructor
  · intro h
    rcases (first_product_testBit f (3843 + p)).1 h.1 with ⟨k, hk, hke, hkf⟩
    rcases (mask_testBit p).1 h.2 with ⟨s, hs, hse⟩
    rw [← hse] at hke
    have hks := first_geometry hs hk hke
    exact (byte_testBit f p).2 ⟨k % 256, Nat.mod_lt _ (by decide),
      hks ▸ hse, hkf⟩
  · intro h
    rcases (byte_testBit f p).1 h with ⟨s, hs, hse, hsf⟩
    rcases first_witness s hs with ⟨k, hk, hke, hkm⟩
    constructor
    · exact (first_product_testBit f (3843 + p)).2 ⟨k, hk, by rw [hke, hse], by simpa only [hkm] using hsf⟩
    · exact (mask_testBit p).2 ⟨s, hs, hse⟩

theorem out3_testBit (p : Nat) : out3.testBit p = true ↔
    ∃ i, i < 254 ∧ 3 * (i + 2) = p := by
  rw [out3_eq]
  apply sparseSum_ones_testBit
  intro a b _ _ heq
  omega

theorem second_extraction (f : Nat → Bool) :
    Nat.land (Nat.shiftRight (sparseSum byteCoord (bitCoeff f) 256 * c3) 11712) out3 =
      Nat.land (sparseSum (fun s => 3 * s) (bitCoeff f) 256) out3 := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply bool_eq_of_true_iff
  simp only [Nat.land_eq, Nat.shiftRight_eq', Nat.testBit_and,
    Nat.testBit_shiftRight, second_product_eq]
  cases hm : out3.testBit p with
  | false => simp
  | true =>
    simp only [Bool.and_true]
    rcases (out3_testBit p).1 hm with ⟨i, hi, hpe⟩
    have hbound : p < 768 := by omega
    constructor
    · intro h
      rcases (second_product_testBit f (11712 + p)).1 h with ⟨k, hk, hke, hkf⟩
      have hs := second_geometry hk hbound hke
      exact (packed_testBit f p).2 ⟨k % 256, Nat.mod_lt _ (by decide), hs.symm, hkf⟩
    · intro h
      rcases (packed_testBit f p).1 h with ⟨s, hs, hse, hsf⟩
      let k := s + 256 * (3 - s / 64)
      have hg := grid_index 256 s (3 - s / 64) hs
      have hb : k < 1024 := by
        dsimp [k]
        omega
      have hcoord : secondCoord k = 11712 + 3 * s := by
        unfold secondCoord byteCoord
        change byteCoord (k % 256) + 3904 * (k / 256) = 11712 + 3 * s
        rw [hg.1, hg.2, byteCoord]
        have hdec := Nat.div_add_mod s 64
        omega
      exact (second_product_testBit f (11712 + p)).2
        ⟨k, hb, by rw [hcoord, hse], by simpa [k, hg.1] using hsf⟩

theorem plane31_bridge : R110CoupledCarryProbe.plane31 = R110Mul2Probe.plane31 := by decide

/-- The fused left-shift version of q3's first product shift. -/
theorem shifted_first_product_shift (x : Nat) :
    Nat.shiftRight (Nat.shiftLeft x 31 * a3) 3874 = Nat.shiftRight (x * a3) 3843 := by
  simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.shiftRight_eq',
    Nat.shiftRight_eq_div_pow]
  rw [show (x * 2 ^ 31) * a3 = (x * a3) * 2 ^ 31 by ac_rfl,
    show 3874 = 3843 + 31 by decide, Nat.pow_add]
  exact Nat.mul_div_mul_right (x * a3) (2 ^ 3843) (Nat.two_pow_pos 31)

/-- Fuse the selected plane without dropping its mask. -/
theorem fused_first_extraction (raw : Nat) :
    Nat.land (Nat.shiftRight (Nat.land raw plane31 * a3) 3874) m3 =
      sparseSum byteCoord (bitCoeff (fun i => raw.testBit (64 * i + 31))) 256 := by
  have hplane := FusedH3.planeMask_eq_shift raw
  rw [← plane31_bridge] at hplane
  have hprojected := FusedH3.projected_eq_iso raw
  rw [hplane, hprojected, shifted_first_product_shift]
  exact first_extraction (fun i => raw.testBit (64 * i + 31))

/-- The complete two-product initializer projection, before its low-cell
mask and final decode. -/
theorem fused_packed_extraction (raw : Nat) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight (Nat.land raw plane31 * a3) 3874) m3 * c3) 11712) out3 =
      Nat.land (sparseSum (fun s => 3 * s) (bitCoeff (fun i => raw.testBit (64 * i + 31))) 256) out3 := by
  rw [fused_first_extraction, second_extraction]

#print axioms first_extraction
#print axioms second_extraction
#print axioms fused_packed_extraction

end Q3
