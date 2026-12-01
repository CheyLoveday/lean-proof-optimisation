import Q3DecoderBounds
import Q3Carry

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3Product

open DeepReviewLocal
open Q3Carry

/-- Equality of finite base-eight weighted sums with equal named coefficients. -/
theorem weightedSum_congr (f g : Nat → Nat) (n : Nat)
    (hfg : ∀ i, i < n → f i = g i) : weightedSum f n = weightedSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc
      weightedSum f (k + 1) = weightedSum f k + f k * 8 ^ k := rfl
      _ = weightedSum g k + g k * 8 ^ k := by rw [ih (fun i hi => hfg i (by omega)), hfg k (by omega)]
      _ = weightedSum g (k + 1) := rfl

/-- Read a base-eight weighted digit vector from its first cell. -/
theorem weightedSum_cons (coeff : Nat → Nat) (N : Nat) :
    weightedSum coeff (N + 1) = coeff 0 + 8 * weightedSum (fun i => coeff (i + 1)) N := by
  induction N with
  | zero => simp [weightedSum]
  | succ n ih =>
    calc
      weightedSum coeff (n + 2) = weightedSum coeff (n + 1) + coeff (n + 1) * 8 ^ (n + 1) := rfl
      _ = coeff 0 + 8 * weightedSum (fun i => coeff (i + 1)) n + coeff (n + 1) * 8 ^ (n + 1) := by rw [ih]
      _ = coeff 0 + 8 * weightedSum (fun i => coeff (i + 1)) (n + 1) := by
        rw [weightedSum, Nat.mul_add, Nat.pow_succ]
        ac_rfl

/-- Scalar multiplication acts through a weighted digit vector. -/
theorem weightedSum_scalar (a : Nat) (coeff : Nat → Nat) (N : Nat) :
    a * weightedSum coeff N = weightedSum (fun i => a * coeff i) N := by
  induction N with
  | zero => rfl
  | succ k ih =>
      calc
        a * weightedSum coeff (k + 1) = a * (weightedSum coeff k + coeff k * 8 ^ k) := rfl
        _ = a * weightedSum coeff k + a * coeff k * 8 ^ k :=
          (Nat.mul_add a (weightedSum coeff k) (coeff k * 8 ^ k)).trans
            (congrArg (fun n : Nat => a * weightedSum coeff k + n)
              (Nat.mul_assoc a (coeff k) (8 ^ k)).symm)
        _ = weightedSum (fun i => a * coeff i) k + a * coeff k * 8 ^ k := by
          exact congrArg (fun n : Nat => n + a * coeff k * 8 ^ k) ih
        _ = weightedSum (fun i => a * coeff i) (k + 1) := rfl

/-- Addition acts through a weighted digit vector. -/
theorem weightedSum_add (f g : Nat → Nat) (N : Nat) :
    weightedSum (fun i => f i + g i) N = weightedSum f N + weightedSum g N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    calc
      weightedSum (fun i => f i + g i) (k + 1) =
          weightedSum (fun i => f i + g i) k + (f k + g k) * 8 ^ k := rfl
      _ = weightedSum f k + weightedSum g k + (f k + g k) * 8 ^ k := by rw [ih]
      _ = (weightedSum f k + f k * 8 ^ k) + (weightedSum g k + g k * 8 ^ k) := by rw [Nat.add_mul]; ac_rfl
      _ = weightedSum f (k + 1) + weightedSum g (k + 1) := rfl

/-- Exact decomposition of the cyclic previous-cell polynomial. -/
theorem cyclic_previous_rep (coeff : Nat → Nat) (N : Nat) (hn : 0 < N) :
    weightedSum (fun i => coeff ((i + N - 1) % N)) N =
      coeff (N - 1) + 8 * weightedSum coeff (N - 1) := by
  cases N with
  | zero => omega
  | succ k =>
    have hfirst : (0 + (k + 1) - 1) % (k + 1) = k := by
      have hs : 0 + (k + 1) - 1 = k := by omega
      rw [hs, Nat.mod_eq_of_lt]
      exact Nat.lt_succ_self k
    have htail : weightedSum (fun i => coeff ((i + 1 + (k + 1) - 1) % (k + 1))) k =
        weightedSum coeff k := by
      apply weightedSum_congr
      intro i hi
      have hs : i + 1 + (k + 1) - 1 = i + (k + 1) := by omega
      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (show i < k + 1 by omega)]
    calc
      weightedSum (fun i => coeff ((i + (k + 1) - 1) % (k + 1))) (k + 1) =
          coeff ((0 + (k + 1) - 1) % (k + 1)) +
            8 * weightedSum (fun i => coeff ((i + 1 + (k + 1) - 1) % (k + 1))) k :=
        weightedSum_cons _ _
      _ = coeff k + 8 * weightedSum coeff k := by rw [hfirst, htail]

/-- A scalar wraps once around the actual cyclic modulus. -/
theorem modulus_wrap_mul (a n : Nat) : a + a * (8 ^ n - 1) = a * 8 ^ n := by
  rw [Nat.mul_sub_left_distrib]
  have hlow : a ≤ a * 8 ^ n := by
    calc
      a = a * 1 := (Nat.mul_one _).symm
      _ ≤ a * 8 ^ n := by
        apply Nat.mul_le_mul_left
        have hp : 0 < 8 ^ n := Nat.pow_pos (by decide)
        omega
  omega

/-- The cyclic previous-cell rotation has an explicit modulus multiple when
compared with an ordinary one-base-eight-place shift. -/
theorem cyclic_previous_raw (coeff : Nat → Nat) (N : Nat) (hn : 0 < N) :
    weightedSum (fun i => coeff ((i + N - 1) % N)) N + coeff (N - 1) * (8 ^ N - 1) =
      8 * weightedSum coeff N := by
  rw [cyclic_previous_rep coeff N hn]
  have hlow : coeff (N - 1) ≤ coeff (N - 1) * 8 ^ N := by
    calc
      coeff (N - 1) = coeff (N - 1) * 1 := (Nat.mul_one _).symm
      _ ≤ coeff (N - 1) * 8 ^ N := by
        apply Nat.mul_le_mul_left
        have hp : 0 < 8 ^ N := Nat.pow_pos (by decide)
        omega
  have hwrap : coeff (N - 1) + coeff (N - 1) * (8 ^ N - 1) = coeff (N - 1) * 8 ^ N := by
    rw [Nat.mul_sub_left_distrib]
    omega
  cases N with
  | zero => omega
  | succ k =>
    calc
      coeff k + 8 * weightedSum coeff k + coeff k * (8 ^ (k + 1) - 1) =
          8 * weightedSum coeff k + (coeff k + coeff k * (8 ^ (k + 1) - 1)) := by omega
      _ = 8 * weightedSum coeff k + coeff k * 8 ^ (k + 1) := by
        have hw := hwrap
        simp only [Nat.add_sub_cancel] at hw
        rw [hw]
      _ = 8 * (weightedSum coeff k + coeff k * 8 ^ k) := by
        rw [Nat.pow_succ]
        simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
      _ = 8 * weightedSum coeff (k + 1) := rfl

/-- Eliminating the explicit wrap multiple under the actual modulus. -/
theorem cyclic_previous_mod (coeff : Nat → Nat) (N : Nat) (hn : 0 < N) :
    (weightedSum (fun i => coeff ((i + N - 1) % N)) N) % (8 ^ N - 1) =
      (8 * weightedSum coeff N) % (8 ^ N - 1) := by
  have hraw := cyclic_previous_raw coeff N hn
  calc
    (weightedSum (fun i => coeff ((i + N - 1) % N)) N) % (8 ^ N - 1) =
        (weightedSum (fun i => coeff ((i + N - 1) % N)) N +
          (8 ^ N - 1) * coeff (N - 1)) % (8 ^ N - 1) :=
      (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (weightedSum (fun i => coeff ((i + N - 1) % N)) N + coeff (N - 1) * (8 ^ N - 1)) % (8 ^ N - 1) := by
      rw [Nat.mul_comm (8 ^ N - 1) (coeff (N - 1))]
    _ = (8 * weightedSum coeff N) % (8 ^ N - 1) := by rw [hraw]

/-- Exact decomposition of the cyclic next-cell polynomial. -/
theorem cyclic_next_rep (coeff : Nat → Nat) (N : Nat) (hn : 0 < N) :
    weightedSum (fun i => coeff ((i + 1) % N)) N =
      weightedSum (fun i => coeff (i + 1)) (N - 1) + coeff 0 * 8 ^ (N - 1) := by
  cases N with
  | zero => omega
  | succ k =>
    have htail : weightedSum (fun i => coeff ((i + 1) % (k + 1))) k =
        weightedSum (fun i => coeff (i + 1)) k := by
      apply weightedSum_congr
      intro i hi
      exact congrArg coeff (Nat.mod_eq_of_lt (by omega : i + 1 < k + 1))
    calc
      weightedSum (fun i => coeff ((i + 1) % (k + 1))) (k + 1) =
          weightedSum (fun i => coeff ((i + 1) % (k + 1))) k + coeff ((k + 1) % (k + 1)) * 8 ^ k := rfl
      _ = weightedSum (fun i => coeff (i + 1)) k + coeff 0 * 8 ^ k := by
        rw [htail, Nat.mod_self]

/-- The corresponding raw identity for multiplication by `8^(N-1)`. -/
theorem cyclic_next_raw (coeff : Nat → Nat) (N : Nat) (hnSeg : 0 < N) :
    weightedSum (fun i => coeff ((i + 1) % N)) N +
      weightedSum (fun i => coeff (i + 1)) (N - 1) * (8 ^ N - 1) =
      weightedSum coeff N * 8 ^ (N - 1) := by
  rw [cyclic_next_rep coeff N hnSeg]
  have hmul : weightedSum (fun i => coeff (i + 1)) (N - 1) * 8 ^ N =
      8 * (weightedSum (fun i => coeff (i + 1)) (N - 1) * 8 ^ (N - 1)) := by
    have hpow : 8 ^ N = 8 ^ (N - 1) * 8 := by
      calc
        8 ^ N = 8 ^ (N - 1 + 1) := by rw [Nat.sub_add_cancel hnSeg]
        _ = 8 ^ (N - 1) * 8 := Nat.pow_succ 8 (N - 1)
    rw [hpow]
    calc
      weightedSum (fun i => coeff (i + 1)) (N - 1) * (8 ^ (N - 1) * 8) =
          (weightedSum (fun i => coeff (i + 1)) (N - 1) * 8) * 8 ^ (N - 1) := by
            ac_rfl
      _ = 8 * (weightedSum (fun i => coeff (i + 1)) (N - 1) * 8 ^ (N - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (weightedSum (fun i => coeff (i + 1)) (N - 1)) 8]
  have ht := modulus_wrap_mul (weightedSum (fun i => coeff (i + 1)) (N - 1)) N
  have hcons : weightedSum coeff N = coeff 0 +
      8 * weightedSum (fun i => coeff (i + 1)) (N - 1) := by
    calc
      weightedSum coeff N = weightedSum coeff (N - 1 + 1) := by rw [Nat.sub_add_cancel hnSeg]
      _ = coeff 0 + 8 * weightedSum (fun i => coeff (i + 1)) (N - 1) := weightedSum_cons _ _
  rw [hcons]
  calc
    weightedSum (fun i => coeff (i + 1)) (N - 1) + coeff 0 * 8 ^ (N - 1) +
        weightedSum (fun i => coeff (i + 1)) (N - 1) * (8 ^ N - 1) =
      coeff 0 * 8 ^ (N - 1) +
        (weightedSum (fun i => coeff (i + 1)) (N - 1) +
          weightedSum (fun i => coeff (i + 1)) (N - 1) * (8 ^ N - 1)) := by omega
    _ = coeff 0 * 8 ^ (N - 1) + weightedSum (fun i => coeff (i + 1)) (N - 1) * 8 ^ N := by rw [ht]
    _ = coeff 0 * 8 ^ (N - 1) + 8 * (weightedSum (fun i => coeff (i + 1)) (N - 1) * 8 ^ (N - 1)) := by rw [hmul]
    _ = (coeff 0 + 8 * weightedSum (fun i => coeff (i + 1)) (N - 1)) * 8 ^ (N - 1) := by rw [Nat.add_mul, ← Nat.mul_assoc]

/-- Modular form of the next-cell rotation. -/
theorem cyclic_next_mod (coeff : Nat → Nat) (N : Nat) (hn : 0 < N) :
    (weightedSum (fun i => coeff ((i + 1) % N)) N) % (8 ^ N - 1) =
      (weightedSum coeff N * 8 ^ (N - 1)) % (8 ^ N - 1) := by
  have hraw := cyclic_next_raw coeff N hn
  calc
    (weightedSum (fun i => coeff ((i + 1) % N)) N) % (8 ^ N - 1) =
        (weightedSum (fun i => coeff ((i + 1) % N)) N +
          (8 ^ N - 1) * weightedSum (fun i => coeff (i + 1)) (N - 1)) % (8 ^ N - 1) :=
      (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (weightedSum (fun i => coeff ((i + 1) % N)) N +
          weightedSum (fun i => coeff (i + 1)) (N - 1) * (8 ^ N - 1)) % (8 ^ N - 1) := by
      rw [Nat.mul_comm (8 ^ N - 1) (weightedSum (fun i => coeff (i + 1)) (N - 1))]
    _ = (weightedSum coeff N * 8 ^ (N - 1)) % (8 ^ N - 1) := by rw [hraw]

/-- Additive compatibility of modular sums, keeping all intermediate
remainders explicit rather than deleting off-plane monomials globally. -/
theorem congr3_mod (M a b c a' b' c' : Nat)
    (ha : a % M = a' % M) (hb : b % M = b' % M) (hc : c % M = c' % M) :
    (a + b + c) % M = (a' + b' + c') % M := by
  calc
    (a + b + c) % M = (a % M + b % M + c % M) % M := by
      simp only [Nat.add_mod, Nat.mod_mod]
    _ = (a' % M + b' % M + c' % M) % M := by rw [ha, hb, hc]
    _ = (a' + b' + c') % M := by
      simp only [Nat.add_mod, Nat.mod_mod]

/-- The Boolean cyclic coefficient word is the sum of its three rotated
Boolean source words, with their actual coefficients 1, 3 and 3. -/
theorem cyclic_coefficient_decomposition (N : Nat) (row : Nat → Bool) :
    weightedSum (cyclicCoeff N row) N =
      weightedSum (fun i => bit (row ((i + N - 1) % N))) N +
        3 * weightedSum (fun i => bit (row i)) N +
        3 * weightedSum (fun i => bit (row ((i + 1) % N))) N := by
  have hcenter : weightedSum (fun i => bit (row (i % N))) N =
      weightedSum (fun i => bit (row i)) N := by
    apply weightedSum_congr
    intro i hi
    rw [Nat.mod_eq_of_lt hi]
  unfold cyclicCoeff localCoeff
  rw [weightedSum_add, weightedSum_add,
    ← weightedSum_scalar 3 (fun i => bit (row (i % N))) N,
    ← weightedSum_scalar 3 (fun i => bit (row ((i + 1) % N))) N,
    hcenter]

/-- Lifting a remainder equality through a fixed scalar multiplier. -/
theorem mod_mul_const (k a b M : Nat) (h : a % M = b % M) :
    (k * a) % M = (k * b) % M := by
  calc
    (k * a) % M = (k % M * (a % M)) % M := Nat.mul_mod k a M
    _ = (k % M * (b % M)) % M := by rw [h]
    _ = (k * b) % M := (Nat.mul_mod k b M).symm

/-- The cyclic weighted-product/remainder bridge. The only extra terms
removed modulo `8^N-1` are the two explicit rotation wrap multiples. -/
theorem cyclic_product_mod (N : Nat) (row : Nat → Bool) (hn : 0 < N) :
    (weightedSum (fun i => bit (row i)) N * (3 + 8 + 3 * 8 ^ (N - 1))) % (8 ^ N - 1) =
      (weightedSum (cyclicCoeff N row) N) % (8 ^ N - 1) := by
  let source := weightedSum (fun i => bit (row i)) N
  let previous := weightedSum (fun i => bit (row ((i + N - 1) % N))) N
  let following := weightedSum (fun i => bit (row ((i + 1) % N))) N
  have hnext : (3 * following) % (8 ^ N - 1) =
      (3 * (source * 8 ^ (N - 1))) % (8 ^ N - 1) := by
    exact mod_mul_const 3 _ _ _ (cyclic_next_mod (fun i => bit (row i)) N hn)
  calc
    (source * (3 + 8 + 3 * 8 ^ (N - 1))) % (8 ^ N - 1) =
        (source * 3 + source * 8 + source * (3 * 8 ^ (N - 1))) % (8 ^ N - 1) := by
          rw [Nat.mul_add, Nat.mul_add]
    _ = (8 * source + 3 * source + 3 * (source * 8 ^ (N - 1))) % (8 ^ N - 1) := by
      rw [Nat.add_comm (source * 3) (source * 8), Nat.mul_left_comm, Nat.mul_comm source 3,
      Nat.mul_comm source 8]
    _ = (previous + 3 * source + 3 * following) % (8 ^ N - 1) := by
      apply congr3_mod
      · exact (cyclic_previous_mod (fun i => bit (row i)) N hn).symm
      · rfl
      · exact hnext.symm
    _ = (weightedSum (cyclicCoeff N row) N) % (8 ^ N - 1) := by
      rw [cyclic_coefficient_decomposition N row]

/-- A Boolean base-eight weighted word as an ordinary sparse sum. -/
theorem weightedSum_sparse (row : Nat → Bool) (N : Nat) :
    weightedSum (fun i => bit (row i)) N =
      FusedH3.sparseSum (fun i => 3 * i) (FusedH3.bitCoeff row) N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have hpow : 8 ^ k = 2 ^ (3 * k) := by rw [Nat.pow_mul]
    calc
      weightedSum (fun i => bit (row i)) (k + 1) =
          weightedSum (fun i => bit (row i)) k + bit (row k) * 8 ^ k := rfl
      _ = FusedH3.sparseSum (fun i => 3 * i) (FusedH3.bitCoeff row) k +
          FusedH3.bitCoeff row k * 8 ^ k := by rw [ih]; rfl
      _ = FusedH3.sparseSum (fun i => 3 * i) (FusedH3.bitCoeff row) (k + 1) := by
        rw [FusedH3.sparseSum, hpow]

/-- The q3 compact representation is exactly its Boolean weighted row. -/
theorem compactWord_weighted (row : Nat → Bool) :
    Q3Decoder.compactWord 1 row = weightedSum (fun i => bit (row i)) 256 := by
  rw [weightedSum_sparse]
  unfold Q3Decoder.compactWord
  apply FusedH3.sparseSum_congr <;> intro i hi
  · exact Q3Decoder.compact_one i
  · rfl

/-- The q3 multiplier is the generic cyclic multiplier at width 256. -/
theorem mult3_shape : R110CoupledCarryProbe.mult3 = 3 + 8 + 3 * 8 ^ 255 := by decide

/-- The q3 modulus is the generic base-eight cyclic modulus at width 256. -/
theorem modulus3_shape : R110CoupledCarryProbe.modulus3 = 8 ^ 256 - 1 := by decide

/-- The literal q3 product has exactly the cyclic coefficient residue. -/
theorem q3_product_mod (row : Nat → Bool) :
    (Q3Decoder.compactWord 1 row * R110CoupledCarryProbe.mult3) %
      R110CoupledCarryProbe.modulus3 = (weightedSum (cyclicCoeff 256 row) 256) %
        R110CoupledCarryProbe.modulus3 := by
  rw [compactWord_weighted, mult3_shape, modulus3_shape]
  simpa using cyclic_product_mod 256 row (by decide)

#print axioms cyclic_product_mod
#print axioms q3_product_mod

#print axioms cyclic_next_mod
#print axioms cyclic_coefficient_decomposition

#print axioms cyclic_previous_mod

end Q3Product
