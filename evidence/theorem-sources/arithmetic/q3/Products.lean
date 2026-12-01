import R110Mul2Probes
import Product

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace FusedH3

open R110Mul2Probe

/-- Byte `q`, with eight dense source cells in every 512-bit block. -/
def byteBlockExponent (s : Nat) : Nat := 512 * (s / 8) + s % 8

theorem byteBlockExponent_injective {a b : Nat} (ha : a < 256) (hb : b < 256)
    (heq : byteBlockExponent a = byteBlockExponent b) : a = b := by
  unfold byteBlockExponent at heq
  have ha' := Nat.div_add_mod a 8
  have hb' := Nat.div_add_mod b 8
  omega

/-- The second product labels source cell `k%256` and multiplier bit `k/256`. -/
def secondCoord (k : Nat) : Nat := byteBlockExponent (k % 256) + 504 * (k / 256)

theorem secondCoord_injective {a b : Nat} (ha : a < 8192) (hb : b < 8192)
    (heq : secondCoord a = secondCoord b) : a = b := by
  have ha256 := Nat.div_add_mod a 256
  have hb256 := Nat.div_add_mod b 256
  have ha8 := Nat.div_add_mod (a % 256) 8
  have hb8 := Nat.div_add_mod (b % 256) 8
  have hmod := congrArg (fun n : Nat => n % 8) heq
  unfold secondCoord byteBlockExponent at heq hmod
  have hgrid : 64 * (a % 256 / 8) + 63 * (a / 256) =
      64 * (b % 256 / 8) + 63 * (b / 256) := by omega
  have hrem : (a % 256) % 8 = (b % 256) % 8 := by omega
  have hfirst := DeepReviewLocal.first_product_exponents_injective
    (a % 256 / 8) (b % 256 / 8) (a / 256) (b / 256) 64
    (by decide) (by omega) (by omega) hgrid
  omega

set_option maxHeartbeats 1000000 in
theorem a3_eq : a3 = sparseSum (fun j => 63 * j) (fun _ => 1) 8 := by decide

set_option maxHeartbeats 1000000 in
theorem m3_eq : m3 = sparseSum byteBlockExponent (fun _ => 1) 256 := by decide

set_option maxHeartbeats 1000000 in
theorem c3_eq : c3 = sparseSum (fun j => 504 * j) (fun _ => 1) 32 := by decide

theorem outputMask_eq : outputMask = 2 ^ 256 - 1 := by decide

theorem plane31_eq : plane31 = sparseSum (fun i => 64 * i + 31) (fun _ => 1) 256 := by
  decide

/-- The actual first product, with multiplier positions from the quotient and
input lanes from the remainder of the flattened index. -/
theorem first_product_eq (f : Nat → Bool) :
    R110P256.iso f * a3 = sparseSum productCoord (fun k => bitCoeff f (k % 256)) 2048 := by
  rw [iso_eq_sparseSum, Nat.mul_comm, a3_eq, sparseSum_bool_mul]
  apply sparseSum_congr <;> intro i hi
  · unfold productCoord
    omega
  · rfl

/-- The actual second product, before shifting and truncation. -/
theorem second_product_eq (f : Nat → Bool) :
    sparseSum byteBlockExponent (bitCoeff f) 256 * c3 =
      sparseSum secondCoord (fun k => bitCoeff f (k % 256)) 8192 := by
  rw [Nat.mul_comm, c3_eq, sparseSum_bool_mul]
  apply sparseSum_congr <;> intro i hi
  · unfold secondCoord
    omega
  · rfl

theorem sparseSum_ones_testBit (exponent : Nat → Nat) (n : Nat)
    (hinj : ∀ i j : Nat, i < n → j < n → exponent i = exponent j → i = j)
    (p : Nat) :
    (sparseSum exponent (fun _ => 1) n).testBit p = true ↔
      ∃ i, i < n ∧ exponent i = p := by
  simpa using sparseSum_testBit exponent (fun _ => 1) n hinj (fun _ => Nat.le_refl 1) p

end FusedH3
