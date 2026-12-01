import Submission
import DeepReviewLocal
import BitDisjoint

namespace FusedH3

open DeepReviewLocal

/-- Splitting a sparse sum is an ordinary polynomial decomposition, and does
not depend on the indices being sorted. -/
theorem sparseSum_split (exponent coeff : Nat → Nat) (n m : Nat) :
    sparseSum exponent coeff (n + m) = sparseSum exponent coeff n +
      sparseSum (fun i => exponent (n + i)) (fun i => coeff (n + i)) m := by
  induction m with
  | zero => simp [sparseSum]
  | succ m ih =>
    rw [show n + (m + 1) = n + m + 1 by omega, sparseSum, sparseSum, ih]
    ac_rfl

/-- Multiplication by a power of two shifts every exponent, without any change
of coefficient or use of the global carry-free condition. -/
theorem sparseSum_mul_pow_left (exponent coeff : Nat → Nat) (k n : Nat) :
    2 ^ k * sparseSum exponent coeff n =
      sparseSum (fun i => exponent i + k) coeff n := by
  induction n with
  | zero => simp [sparseSum]
  | succ n ih =>
    rw [sparseSum, sparseSum, Nat.mul_add, ih]
    congr 1
    calc
      2 ^ k * (coeff n * 2 ^ exponent n) = coeff n * (2 ^ k * 2 ^ exponent n) := by
        ac_rfl
      _ = coeff n * 2 ^ (exponent n + k) := by rw [Nat.pow_add]; ac_rfl

theorem sparseSum_mul_pow_right (exponent coeff : Nat → Nat) (k n : Nat) :
    sparseSum exponent coeff n * 2 ^ k =
      sparseSum (fun i => exponent i + k) coeff n := by
  rw [Nat.mul_comm, sparseSum_mul_pow_left]

theorem grid_index (m i j : Nat) (hi : i < m) :
    (i + m * j) % m = i ∧ (i + m * j) / m = j := by
  have hm : 0 < m := Nat.zero_lt_of_lt hi
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hi, Nat.zero_add]

theorem sparseSum_congr (exponent exponent' coeff coeff' : Nat → Nat) (n : Nat)
    (he : ∀ i, i < n → exponent i = exponent' i)
    (hc : ∀ i, i < n → coeff i = coeff' i) :
    sparseSum exponent coeff n = sparseSum exponent' coeff' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      sparseSum exponent coeff (n + 1) = sparseSum exponent coeff n +
          coeff n * 2 ^ exponent n := rfl
      _ = sparseSum exponent' coeff' n + coeff' n * 2 ^ exponent' n := by
        rw [ih (fun i hi => he i (by omega)) (fun i hi => hc i (by omega)),
          he n (Nat.lt_succ_self n), hc n (Nat.lt_succ_self n)]
      _ = sparseSum exponent' coeff' (n + 1) := rfl

/-- Multiplication by a scalar acts on the coefficients. -/
theorem sparseSum_mul_const (exponent coeff : Nat → Nat) (c n : Nat) :
    sparseSum exponent coeff n * c = sparseSum exponent (fun i => coeff i * c) n := by
  induction n with
  | zero => simp [sparseSum]
  | succ n ih => rw [sparseSum, sparseSum, Nat.add_mul, ih]; ac_rfl

/-- Polynomial multiplication, in column-major indexing. -/
theorem sparseSum_mul (a f b g : Nat → Nat) (n m : Nat) :
    sparseSum a f n * sparseSum b g m =
      sparseSum (fun k => a (k / m) + b (k % m))
        (fun k => f (k / m) * g (k % m)) (n * m) := by
  induction n with
  | zero => simp [sparseSum]
  | succ n ih =>
    have hscale : (f n * 2 ^ a n) * sparseSum b g m =
        sparseSum (fun i => a n + b i) (fun i => f n * g i) m := by
      calc
        (f n * 2 ^ a n) * sparseSum b g m = f n * (sparseSum b g m * 2 ^ a n) := by
          ac_rfl
        _ = f n * sparseSum (fun i => b i + a n) g m := by
          rw [sparseSum_mul_pow_right]
        _ = sparseSum (fun i => b i + a n) g m * f n := Nat.mul_comm _ _
        _ = sparseSum (fun i => b i + a n) (fun i => g i * f n) m :=
          sparseSum_mul_const _ _ _ _
        _ = sparseSum (fun i => a n + b i) (fun i => f n * g i) m := by
          apply sparseSum_congr <;> intro i hi
          · omega
          · exact Nat.mul_comm _ _
    have htail :
        sparseSum (fun i => a n + b i) (fun i => f n * g i) m =
        sparseSum (fun i => a ((n * m + i) / m) + b ((n * m + i) % m))
          (fun i => f ((n * m + i) / m) * g ((n * m + i) % m)) m := by
      have hi_mod (i : Nat) : i < m → (n * m + i) % m = i := by
        intro hi
        have hnew := grid_index m i n hi
        rw [Nat.mul_comm n m, Nat.add_comm]
        exact hnew.1
      have hi_div (i : Nat) : i < m → (n * m + i) / m = n := by
        intro hi
        have hnew := grid_index m i n hi
        rw [Nat.mul_comm n m, Nat.add_comm]
        exact hnew.2
      apply sparseSum_congr <;> intro i hi
      · simp only [hi_mod i hi, hi_div i hi]
      · simp only [hi_mod i hi, hi_div i hi]
    calc
      sparseSum a f (n + 1) * sparseSum b g m =
          sparseSum a f n * sparseSum b g m + (f n * 2 ^ a n) * sparseSum b g m := by
        rw [sparseSum, Nat.add_mul]
      _ = sparseSum (fun k => a (k / m) + b (k % m))
          (fun k => f (k / m) * g (k % m)) (n * m) +
          sparseSum (fun i => a n + b i) (fun i => f n * g i) m := by rw [ih, hscale]
      _ = sparseSum (fun k => a (k / m) + b (k % m))
          (fun k => f (k / m) * g (k % m)) ((n + 1) * m) := by
        rw [show (n + 1) * m = n * m + m by rw [Nat.add_mul, Nat.one_mul], sparseSum_split]
        exact congrArg (fun t : Nat =>
          sparseSum (fun k => a (k / m) + b (k % m))
            (fun k => f (k / m) * g (k % m)) (n * m) + t) htail

/-- A Boolean sparse word times a sum of powers of two. -/
theorem sparseSum_bool_mul (a b : Nat → Nat) (f : Nat → Bool) (n m : Nat) :
    sparseSum a (fun _ => 1) n * sparseSum b (bitCoeff f) m =
      sparseSum (fun k => a (k / m) + b (k % m))
        (fun k => bitCoeff f (k % m)) (n * m) := by
  simpa only [Nat.one_mul] using sparseSum_mul a (fun _ => 1) b (bitCoeff f) n m

/-- The 256-lane sparse Boolean representation agrees with the existing
  `R110P256.iso` definition from the proven source. -/
theorem iso_eq_sparseSum (f : Nat → Bool) :
    R110P256.iso f = sparseSum (fun i => 64 * i) (bitCoeff f) 256 := by
  unfold R110P256.iso
  induction 256 with
  | zero => rfl
  | succ n ih =>
    rw [sparseSum, R110P256.pack, ih, ← Nat.pow_mul]
    rfl

theorem word_eq_sparseSum (f : Nat → Bool) :
    R110P256.word f = sparseSum id (bitCoeff f) 256 := by
  unfold R110P256.word
  induction 256 with
  | zero => rfl
  | succ n ih =>
    rw [sparseSum, R110P256.pack, ih]
    rfl

/-- The product-grid index is extraction on the labelled basis 64*i+63*j.
This is the finite source of the pairwise non-overlapping monomials. -/
def productCoord (k : Nat) : Nat := 64 * (k % 256) + 63 * (k / 256)

theorem productCoord_injective {a b : Nat} (ha : a < 2048) (hb : b < 2048)
    (heq : productCoord a = productCoord b) : a = b := by
  unfold productCoord at heq
  have ha' : a / 256 < 8 := by omega
  have hb' : b / 256 < 8 := by omega
  have ihrem : a % 256 = b % 256 ∧ a / 256 = b / 256 :=
    first_product_exponents_injective (a % 256) (b % 256)
      (a / 256) (b / 256) 8 (by decide) ha' hb' heq
  have hdecomp_a : 256 * (a / 256) + a % 256 = a := Nat.div_add_mod a 256
  have hdecomp_b : 256 * (b / 256) + b % 256 = b := Nat.div_add_mod b 256
  omega

end FusedH3
