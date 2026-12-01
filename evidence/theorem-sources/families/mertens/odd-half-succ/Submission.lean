import Spec

/-!
# Mertens function from the odd half-tail

`mertensSpec n = ∑_{k ≤ n} μ k`.  Since `μ (2 m) = -μ m` for odd `m` and `μ (2 m) = 0` for even
`m`, the even part of that sum equals minus the odd part below `n / 2`, so it cancels against it:

  `M n = ∑_{n / 2 < k ≤ n, k odd} μ k`.

This sum has about `n / 4` terms instead of `n + 1`, and it is what `impl` evaluates: the index
`j ∈ Finset.range (oddCount n)` is mapped to `firstOdd n + 2 * j`, where `firstOdd n` is the
smallest odd number above `n / 2` and `oddCount n` counts the odd numbers in `(n / 2, n]`.

The universal identity `oddTail n = mertensSpec n` is proved by induction on `n` from the
one-step relation `oddTail (n + 1) = oddTail n + μ (n + 1)`, which is parity case analysis.
-/

namespace Submission

/-! ## A computable Möbius function -/

/-- Möbius values computed from Mathlib's prime factor list. -/
def moebiusByFactors (n : Nat) : Int :=
  if n = 0 then 0
  else if n.primeFactorsList.Nodup then (-1 : Int) ^ n.primeFactorsList.length else 0

theorem moebiusByFactors_eq (n : Nat) : moebiusByFactors n = ArithmeticFunction.moebius n := by
  by_cases hn : n = 0
  · subst n
    simp [moebiusByFactors]
  · simp only [moebiusByFactors, if_neg hn, ArithmeticFunction.moebius, ArithmeticFunction.coe_mk,
      ← Nat.squarefree_iff_nodup_primeFactorsList hn, ArithmeticFunction.cardFactors_apply]

/-! ## The odd half-tail -/

/-- The smallest odd number strictly greater than `n / 2`. -/
def firstOdd (n : Nat) : Nat := n / 2 + 1 + (n / 2) % 2

/-- The number of odd numbers in the interval `(n / 2, n]`. -/
def oddCount (n : Nat) : Nat := (n + 1) / 2 - (n / 2 + 1) / 2

/-- `∑_{n / 2 < k ≤ n, k odd} μ k`, written as a stride-two sum over `Finset.range`. -/
def oddTail (n : Nat) : Int :=
  ∑ j ∈ Finset.range (oddCount n), ArithmeticFunction.moebius (firstOdd n + 2 * j)

/-! ## Three elementary facts about `μ` -/

theorem not_squarefree_four_mul (k : Nat) : ¬ Squarefree (4 * k) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro hall
  exact hall 2 Nat.prime_two ⟨k, by ring⟩

/-- `μ 0 = 0`, since `0` is not squarefree. -/
theorem moebius_zero : ArithmeticFunction.moebius 0 = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro hall
    exact hall 2 Nat.prime_two ⟨0, by ring⟩)

/-- `μ (2 m) = 0` for even `m`: then `4 ∣ 2 m`, so `2 m` is not squarefree. -/
theorem moebius_two_mul_of_even (m : Nat) (hm : m % 2 = 0) :
    ArithmeticFunction.moebius (2 * m) = 0 := by
  have hmul : 2 * m = 4 * (m / 2) := by omega
  rw [hmul]
  exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree (not_squarefree_four_mul (m / 2))

/-- `μ (2 m) = -μ m` for odd `m`: `μ` is multiplicative and `μ 2 = -1`. -/
theorem moebius_two_mul_of_odd (m : Nat) (hm : m % 2 = 1) :
    ArithmeticFunction.moebius (2 * m) = -ArithmeticFunction.moebius m := by
  have hcop : (2 : Nat).gcd m = 1 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm)
  rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
    ArithmeticFunction.isMultiplicative_moebius hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

/-! ## Dropping the first term of a stride-two sum -/

theorem oddTail_drop_front (a c : Nat) (hc : 0 < c) :
    (∑ j ∈ Finset.range c, ArithmeticFunction.moebius (a + 2 * j))
      = ArithmeticFunction.moebius a
        + ∑ j ∈ Finset.range (c - 1), ArithmeticFunction.moebius (a + 2 + 2 * j) := by
  conv_lhs => rw [← Nat.sub_add_cancel hc]
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero]
  have h1 : (∑ k ∈ Finset.range (c - 1), ArithmeticFunction.moebius (a + 2 * (k + 1)))
      = ∑ k ∈ Finset.range (c - 1), ArithmeticFunction.moebius (a + 2 + 2 * k) :=
    Finset.sum_congr rfl fun k _ => by rw [show a + 2 * (k + 1) = a + 2 + 2 * k by ring]
  rw [h1]
  ac_rfl

/-! ## Index arithmetic for `firstOdd` and `oddCount` -/

theorem oddCount_zero : oddCount 0 = 0 := by
  simp only [oddCount]

theorem firstOdd_two_mul_succ (q : Nat) : firstOdd (2 * q + 1) = firstOdd (2 * q) := by
  simp only [firstOdd]
  omega

theorem firstOdd_two_mul (q : Nat) : firstOdd (2 * q) + 2 * oddCount (2 * q) = 2 * q + 1 := by
  simp only [firstOdd, oddCount]
  omega

theorem oddCount_two_mul_succ (q : Nat) : oddCount (2 * q + 1) = oddCount (2 * q) + 1 := by
  simp only [oddCount]
  omega

theorem firstOdd_two_mul_succ_succ (q : Nat) (hq : q % 2 = 0) :
    firstOdd (2 * q + 2) = firstOdd (2 * q + 1) + 2 := by
  simp only [firstOdd]
  omega

theorem firstOdd_two_mul_succ_eq (q : Nat) (hq : q % 2 = 0) : firstOdd (2 * q + 1) = q + 1 := by
  simp only [firstOdd]
  omega

theorem oddCount_two_mul_succ_succ (q : Nat) (hq : q % 2 = 0) :
    oddCount (2 * q + 2) = oddCount (2 * q + 1) - 1 := by
  simp only [oddCount]
  omega

theorem oddCount_two_mul_succ_pos (q : Nat) (hq : q % 2 = 0) : 0 < oddCount (2 * q + 1) := by
  simp only [oddCount]
  omega

theorem firstOdd_two_mul_succ_succ_of_odd (q : Nat) (hq : q % 2 = 1) :
    firstOdd (2 * q + 2) = firstOdd (2 * q + 1) := by
  simp only [firstOdd]
  omega

theorem oddCount_two_mul_succ_succ_of_odd (q : Nat) (hq : q % 2 = 1) :
    oddCount (2 * q + 2) = oddCount (2 * q + 1) := by
  simp only [oddCount]
  omega

/-! ## The one-step relation -/

/-- Step from an even index: the term `2 q + 1` is appended at the top. -/
theorem oddTail_step_even (q : Nat) :
    oddTail (2 * q + 1) = oddTail (2 * q) + ArithmeticFunction.moebius (2 * q + 1) := by
  simp only [oddTail, firstOdd_two_mul_succ q, oddCount_two_mul_succ q, Finset.sum_range_succ,
    firstOdd_two_mul q]

/-- Step `2 q + 1 → 2 q + 2` with `q` even: the first term `q + 1` leaves the window, and
`μ (2 q + 2) = -μ (q + 1)`. -/
theorem oddTail_step_odd_even (q : Nat) (hq : q % 2 = 0) :
    oddTail (2 * q + 2) = oddTail (2 * q + 1) + ArithmeticFunction.moebius (2 * q + 2) := by
  have hmu : ArithmeticFunction.moebius (2 * q + 2) = -ArithmeticFunction.moebius (q + 1) := by
    rw [show 2 * q + 2 = 2 * (q + 1) by ring]
    exact moebius_two_mul_of_odd (q + 1) (by omega)
  have hdrop := oddTail_drop_front (firstOdd (2 * q + 1)) (oddCount (2 * q + 1))
    (oddCount_two_mul_succ_pos q hq)
  simp only [oddTail, firstOdd_two_mul_succ_succ q hq, oddCount_two_mul_succ_succ q hq]
  rw [hmu, hdrop, firstOdd_two_mul_succ_eq q hq]
  ring

/-- Step `2 q + 1 → 2 q + 2` with `q` odd: the window does not change, and
`μ (2 q + 2) = 0`. -/
theorem oddTail_step_odd_odd (q : Nat) (hq : q % 2 = 1) :
    oddTail (2 * q + 2) = oddTail (2 * q + 1) + ArithmeticFunction.moebius (2 * q + 2) := by
  have hmu : ArithmeticFunction.moebius (2 * q + 2) = 0 := by
    rw [show 2 * q + 2 = 2 * (q + 1) by ring]
    exact moebius_two_mul_of_even (q + 1) (by omega)
  simp only [oddTail, firstOdd_two_mul_succ_succ_of_odd q hq, oddCount_two_mul_succ_succ_of_odd q hq]
  rw [hmu, add_zero]

/-- The one-step relation for the odd half-tail. -/
theorem oddTail_succ (n : Nat) :
    oddTail (n + 1) = oddTail n + ArithmeticFunction.moebius (n + 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
    exact oddTail_step_even q
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one q with hq | hq
    · exact oddTail_step_odd_even q hq
    · exact oddTail_step_odd_odd q hq

theorem mertensSpec_succ (n : Nat) :
    mertensSpec (n + 1) = mertensSpec n + ArithmeticFunction.moebius (n + 1) := by
  simp only [mertensSpec, Finset.sum_range_succ]

theorem mertensSpec_zero : mertensSpec 0 = 0 := by
  simp only [mertensSpec, Nat.zero_add, Finset.sum_range_one, moebius_zero]

theorem oddTail_zero : oddTail 0 = 0 := by
  simp only [oddTail, oddCount_zero, Finset.range_zero, Finset.sum_empty]

/-- The odd half-tail sum is the Mertens function. -/
theorem oddTail_eq_mertens (n : Nat) : oddTail n = mertensSpec n := by
  induction n with
  | zero => rw [oddTail_zero, mertensSpec_zero]
  | succ n ih => rw [oddTail_succ, ih, mertensSpec_succ]

/-! ## The implementation and its correctness -/

/-- Mertens function by a stride-two sum over the odd integers above `n / 2`. -/
def impl (n : Nat) : Int :=
  ∑ j ∈ Finset.range (oddCount n), moebiusByFactors (firstOdd n + 2 * j)

theorem impl_eq_oddTail (n : Nat) : impl n = oddTail n := by
  simp only [impl, oddTail]
  exact Finset.sum_congr rfl fun j _ => moebiusByFactors_eq (firstOdd n + 2 * j)

theorem impl_correct : ∀ n : Nat, impl n = mertensSpec n := fun n => by
  rw [impl_eq_oddTail, oddTail_eq_mertens]

end Submission
