import Spec

/-!
# Mertens function, first optimisation attempt: per-value 2-adic shortcut

`mertensSpec n` sums Mathlib's `ArithmeticFunction.moebius` over `0 .. n`.  Mathlib's
`moebius` decides `Squarefree` through a noncomputable instance, so the summation cannot be
evaluated by the kernel; the official worked example therefore computes the Möbius values
from `Nat.primeFactorsList` (`moebiusByFactors`) and bridges once to `ArithmeticFunction.moebius`.

This file keeps the full summation range `0 .. n` (no index-set reduction, no cancellation of
the even-indexed part) and makes each *summand* cheaper instead:

* if `4 ∣ k` then `μ k = 0`, so no factorisation is needed at all;
* if `k = 2 * a` with `a` odd then `μ k = - μ a`, so an even index is served by one factor
  list of its odd half.

Every even index is therefore resolved from a single odd argument, and only `4 ∣ k` is left
uncomputed, which removes a quarter of the factorisations.  The summation itself is a plain
structural recursion `go` with an accumulator invariant, which is also cheaper in the kernel
than folding `Finset.sum` over `Finset.range`.
-/

namespace Submission

/-- Möbius values read off Mathlib's prime-factor list (same computable definition as the
official worked example). -/
def moebiusByFactors (n : Nat) : Int :=
  if n = 0 then 0
  else if n.primeFactorsList.Nodup then (-1 : Int) ^ n.primeFactorsList.length else 0

theorem moebiusByFactors_eq (n : Nat) : moebiusByFactors n = ArithmeticFunction.moebius n := by
  by_cases hn : n = 0
  · subst n
    simp [moebiusByFactors]
  · simp only [moebiusByFactors, if_neg hn, ArithmeticFunction.moebius, ArithmeticFunction.coe_mk,
      ← Nat.squarefree_iff_nodup_primeFactorsList hn, ArithmeticFunction.cardFactors_apply]

/-- `4 * b` is never squarefree, so its Möbius value vanishes. -/
theorem moebius_four_mul (b : Nat) : ArithmeticFunction.moebius (4 * b) = 0 := by
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
  intro h
  have hd : 2 * 2 ∣ 4 * b := ⟨b, by ring⟩
  have hu : IsUnit (2 : Nat) := h 2 hd
  norm_num at hu

/-- Doubling an odd number flips the sign of the Möbius value. -/
theorem moebius_two_mul_of_odd (a : Nat) (ha : a % 2 = 1) :
    ArithmeticFunction.moebius (2 * a) = -ArithmeticFunction.moebius a := by
  have hc : Nat.Coprime 2 a := by
    have h : ¬ (2 ∣ a) := by omega
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr h
  rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hc,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

/-- The cheap summand: no factor list for multiples of `4`, one odd factor list otherwise. -/
def muTerm (k : Nat) : Int :=
  if k % 4 = 0 then 0
  else if k % 2 = 0 then -moebiusByFactors (k / 2)
  else moebiusByFactors k

theorem muTerm_eq (k : Nat) : muTerm k = ArithmeticFunction.moebius k := by
  unfold muTerm
  by_cases h4 : k % 4 = 0
  · have hk : k = 4 * (k / 4) := by omega
    rw [if_pos h4, hk, moebius_four_mul]
  · by_cases h2 : k % 2 = 0
    · have hk : k = 2 * (k / 2) := by omega
      have hodd : (k / 2) % 2 = 1 := by omega
      rw [if_neg h4, if_pos h2, moebiusByFactors_eq]
      conv_rhs => rw [hk]
      exact (moebius_two_mul_of_odd (k / 2) hodd).symm
    · have hodd : k % 2 = 1 := by omega
      rw [if_neg h4, if_neg h2, moebiusByFactors_eq]

/-- Accumulator loop over the full range: `go m = μ 0 + μ 1 + ... + μ (m - 1)`. -/
def go : Nat → Int
  | 0 => 0
  | k + 1 => go k + muTerm k

theorem go_eq (m : Nat) :
    go m = ∑ k ∈ Finset.range m, ArithmeticFunction.moebius k := by
  induction m with
  | zero => simp [go]
  | succ m ih => rw [go, ih, Finset.sum_range_succ, muTerm_eq]

/-- The optimised implementation: a full-range accumulator loop with cheap summands. -/
def impl (n : Nat) : Int := go (n + 1)

theorem impl_correct : ∀ n : Nat, impl n = mertensSpec n := by
  intro n
  simp only [impl, mertensSpec, go_eq]

end Submission
