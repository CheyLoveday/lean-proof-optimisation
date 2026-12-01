import Init.Data.Nat.Bitwise.Lemmas

/-!
Standalone arithmetic phase transport. No dependency on an executable candidate.
Literal constants below are copied from the pinned q3 and high-phase sources:
- e36a486080634a9b212a86949ec471a004e73a49:
  intake/2026-11-17-r110-deep-review/packet/R110CoupledCarryProbes.lean
- c2854bf820af0e2fb5459c8ef0c34baf637a3580:
  problems/ca-rule110/probes/open-drift/archived/R110LateQ3.lean

This proves the exact arithmetic transformation for all Nat inputs and depths.
It does not independently prove the locked Rule 110 spec adapter, initializer,
multiplier decoder, full candidate acceptance, or instruction savings.
-/
namespace R110CompressionPhase

/-- A mask with no low e bits makes the output shift exactly invertible. -/
theorem masked_shift_roundtrip (z mask e : Nat) (hmask : mask % 2 ^ e = 0) :
    (z &&& mask) = 2 ^ e * ((z &&& mask) >>> e) := by
  have hzero : (z &&& mask) % 2 ^ e = 0 := by
    rw [Nat.and_mod_two_pow, hmask, Nat.and_zero]
  rw [Nat.shiftRight_eq_div_pow]
  have h := Nat.mod_add_div (z &&& mask) (2 ^ e)
  rw [hzero, Nat.zero_add] at h
  exact h.symm

/-- Scaling the state and changing its multiplier preserves its residue. -/
theorem scaled_product_mod (a multiplier highMultiplier modulus k x : Nat)
    (h : a * highMultiplier = multiplier + k * modulus) :
    (a * x * highMultiplier) % modulus = (x * multiplier) % modulus := by
  have hprod : a * x * highMultiplier = x * multiplier + (x * k) * modulus := by
    calc
      a * x * highMultiplier = x * (a * highMultiplier) := by ac_rfl
      _ = x * multiplier + (x * k) * modulus := by
        rw [h, Nat.mul_add, ← Nat.mul_assoc x k modulus]
  rw [hprod, Nat.add_mul_mod_self_right]

def shiftedStep (e multiplier modulus bias mask x : Nat) : Nat :=
  (((x * multiplier) % modulus + bias) &&& mask) >>> e

def highStep (highMultiplier modulus bias mask x : Nat) : Nat :=
  ((x * highMultiplier) % modulus + bias) &&& mask

/-- Remove a normalization shift from every step by changing state phase. -/
theorem phase_conjugacy (e multiplier highMultiplier modulus bias mask k x : Nat)
    (hcoef : 2 ^ e * highMultiplier = multiplier + k * modulus)
    (hmask : mask % 2 ^ e = 0) :
    highStep highMultiplier modulus bias mask (2 ^ e * x) =
      2 ^ e * shiftedStep e multiplier modulus bias mask x := by
  unfold highStep shiftedStep
  rw [scaled_product_mod (2 ^ e) multiplier highMultiplier modulus k x hcoef]
  exact masked_shift_roundtrip _ mask e hmask

def mult3 : Nat := 0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b
def modulus3 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def rep3 : Nat := 0x249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249
def plane3 : Nat := 0x924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924924
def multiplierHigh : Nat := 0xd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002

/-- Structural coefficient identity, independent of any input answer. -/
theorem multiplierHigh_identity :
    4 * multiplierHigh = mult3 + 3 * modulus3 := by decide

theorem plane3_mod_four : plane3 % 4 = 0 := by decide

/-- Exact original primitive spelling, retained for source correspondence. -/
def stepQ3 (x : Nat) : Nat :=
  let z := Nat.add (Nat.mod (Nat.mul x mult3) modulus3) rep3
  Nat.shiftRight (Nat.land z plane3) 2

/-- Exact phase-two primitive spelling from R110LateQ3. -/
def stepHigh (x : Nat) : Nat :=
  Nat.land (Nat.add (Nat.mod (Nat.mul x multiplierHigh) modulus3) rep3) plane3

/-- Universal raw-Nat equality; no canonical-row or carry premise is needed. -/
theorem stepHigh_four_mul (x : Nat) :
    stepHigh (4 * x) = 4 * stepQ3 x := by
  exact phase_conjugacy 2 mult3 multiplierHigh modulus3 rep3 plane3 3 x
    multiplierHigh_identity plane3_mod_four

/-- Arbitrary-depth conjugacy through the explicit Nat recursor.
Concrete modular arithmetic stays opaque throughout the induction. -/
theorem high_iter_four_mul (n x : Nat) :
    Nat.rec (motive := fun _ => Nat) (4 * x) (fun _ y => stepHigh y) n =
      4 * Nat.rec (motive := fun _ => Nat) x (fun _ y => stepQ3 y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stepHigh
      (Nat.rec (motive := fun _ => Nat) (4 * x) (fun _ y => stepHigh y) n) =
        4 * stepQ3 (Nat.rec (motive := fun _ => Nat) x (fun _ y => stepQ3 y) n)
    rw [ih, stepHigh_four_mul]

/-- Every terminal decoder can observe the original low-phase state after
one final shift. This does not assume the decoder reconstructs Rule 110. -/
theorem decode_high_iter (decode : Nat → Nat) (n x : Nat) :
    decode (Nat.shiftRight
      (Nat.rec (motive := fun _ => Nat) (4 * x) (fun _ y => stepHigh y) n) 2) =
    decode (Nat.rec (motive := fun _ => Nat) x (fun _ y => stepQ3 y) n) := by
  rw [high_iter_four_mul, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
  simp only [show (2 : Nat) ^ 2 = 4 by decide,
    Nat.mul_comm 4, Nat.mul_div_cancel _ (show 0 < 4 by decide)]

end R110CompressionPhase

#print axioms R110CompressionPhase.masked_shift_roundtrip
#print axioms R110CompressionPhase.scaled_product_mod
#print axioms R110CompressionPhase.phase_conjugacy
#print axioms R110CompressionPhase.multiplierHigh_identity
#print axioms R110CompressionPhase.plane3_mod_four
#print axioms R110CompressionPhase.stepHigh_four_mul
#print axioms R110CompressionPhase.high_iter_four_mul
#print axioms R110CompressionPhase.decode_high_iter

