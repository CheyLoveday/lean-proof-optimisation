import Spec

/-!
# Mertens function from the odd tail of the Möbius function

`mertensSpec n` sums Mathlib's Möbius function over `0 ≤ k ≤ n`.  Since `μ (2m) = -μ m` for odd
`m` and `μ (2m) = 0` for even `m`, the whole sum collapses onto the odd numbers `k` in the
half-open interval `n / 2 < k ≤ n`.  There are `(n+1)/2 - (n/2+1)/2` such numbers and they are
`first, first + 2, first + 4, …` for `first = 2 * ((n/2+1)/2) + 1`, so the Mertens value is a
stride-two sum of about `n/4` Möbius values instead of a sum of all `n+1` of them.
-/

namespace Submission
open Finset

/-- Compute Möbius values using Mathlib's prime-factor lists. -/
def moebiusByFactors (n : Nat) : Int :=
  if n = 0 then 0
  else if n.primeFactorsList.Nodup then (-1 : Int) ^ n.primeFactorsList.length else 0

theorem moebiusByFactors_eq (n : Nat) : moebiusByFactors n = ArithmeticFunction.moebius n := by
  by_cases hn : n = 0
  · subst n
    simp [moebiusByFactors]
  · simp only [moebiusByFactors, if_neg hn, ArithmeticFunction.moebius, ArithmeticFunction.coe_mk,
      ← Nat.squarefree_iff_nodup_primeFactorsList hn, ArithmeticFunction.cardFactors_apply]

/-! ## The doubling identity for `μ` -/

theorem moebius_two_mul (m : Nat) :
    ArithmeticFunction.moebius (2 * m) = if Odd m then -ArithmeticFunction.moebius m else 0 := by
  by_cases hm : Odd m
  · have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
    rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hc,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, if_pos hm]
    ring
  · rw [if_neg hm]
    have he : Even m := Nat.not_odd_iff_even.mp hm
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := even_iff_two_dvd.mp he
    refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree ?_
    intro hsq
    have h2 := Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two
    apply h2
    exact ⟨t, by rw [ht]; ring⟩

/-! ## Odd partial sums of `μ` -/

/-- `μ` summed over the odd numbers in `[0, N]`, as a stride-two range sum. -/
def oddPart (N : Nat) : Int :=
  ∑ i ∈ Finset.range ((N + 1) / 2), ArithmeticFunction.moebius (2 * i + 1)

theorem div2_two_mul (t : Nat) : 2 * t / 2 = t := Nat.mul_div_right t (by decide)

theorem div2_two_mul_add_one (t : Nat) : (2 * t + 1) / 2 = t := by
  rw [Nat.mul_add_div (m := 2) (by decide), Nat.div_eq_of_lt (by decide : 1 < 2), Nat.add_zero]

theorem div2_two_mul_add_two (t : Nat) : (2 * t + 2) / 2 = t + 1 := by
  rw [show 2 * t + 2 = 2 * (t + 1) by ring, div2_two_mul]

theorem div2_two_mul_add_three (t : Nat) : (2 * t + 3) / 2 = t + 1 := by
  rw [show 2 * t + 3 = 2 * (t + 1) + 1 by ring, div2_two_mul_add_one]

theorem div2_two_mul_add_one_add_one (t : Nat) : (2 * t + 1 + 1) / 2 = t + 1 := by
  rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, div2_two_mul]

theorem div2_two_mul_add_one_add_two (t : Nat) : (2 * t + 1 + 1 + 1) / 2 = t + 1 := by
  rw [show 2 * t + 1 + 1 + 1 = 2 * (t + 1) + 1 by ring, div2_two_mul_add_one]

theorem even_two_mul (t : Nat) : Even (2 * t) := ⟨t, by ring⟩

theorem not_even_two_mul_add_one (t : Nat) : ¬ Even (2 * t + 1) := by
  intro h
  obtain ⟨s, hs⟩ := h
  omega

theorem odd_succ_of_even {t : Nat} (h : Even t) : Odd (t + 1) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by omega⟩

theorem not_odd_succ_of_not_even {t : Nat} (h : ¬ Even t) : ¬ Odd (t + 1) := by
  intro ho
  obtain ⟨s, hs⟩ := ho
  exact h ⟨s, by omega⟩

theorem count_succ (N : Nat) : (N + 1 + 1) / 2 = (N + 1) / 2 + if Even N then 1 else 0 := by
  rcases Nat.even_or_odd N with he | ho
  · obtain ⟨t, ht⟩ : ∃ t, N = 2 * t := even_iff_two_dvd.mp he
    rw [ht] at *
    rw [show 2 * t + 1 + 1 = 2 * t + 2 by ring, div2_two_mul_add_two, div2_two_mul_add_one,
      if_pos (even_two_mul t)]
  · obtain ⟨t, ht⟩ : ∃ t, N = 2 * t + 1 := ⟨N / 2, (Nat.two_mul_div_two_add_one_of_odd ho).symm⟩
    rw [ht] at *
    rw [show 2 * t + 1 + 1 + 1 = 2 * t + 3 by ring, div2_two_mul_add_three,
      show 2 * t + 1 + 1 = 2 * t + 2 by ring, div2_two_mul_add_two,
      if_neg (not_even_two_mul_add_one t)]

/-- Two steps of the odd partial sum: the count grows by one and the new odd number is `N+1` or
`N+2` depending on the parity of `N`. -/
theorem oddPart_two (N : Nat) :
    oddPart (N + 1 + 1) = oddPart N + ArithmeticFunction.moebius (2 * ((N + 1) / 2) + 1) := by
  unfold oddPart
  have hc : (N + 1 + 1 + 1) / 2 = (N + 1) / 2 + 1 := by
    rw [show N + 1 + 1 + 1 = (N + 1) + 2 by ring]
    exact Nat.add_div_right (N + 1) (by decide)
  rw [hc, Finset.sum_range_succ]

theorem oddPart_succ (N : Nat) :
    oddPart (N + 1) =
      oddPart N + (if Even N then ArithmeticFunction.moebius (N + 1) else 0) := by
  unfold oddPart
  rw [count_succ N]
  split_ifs with he
  · rw [Finset.sum_range_succ]
    congr 1
    have h1 : (N + 1) / 2 = N / 2 := by
      conv_lhs => rw [← Nat.two_mul_div_two_of_even he]
      rw [div2_two_mul_add_one]
    have h2 : 2 * ((N + 1) / 2) + 1 = N + 1 := by
      rw [h1, Nat.two_mul_div_two_of_even he]
    rw [h2]
  · rw [Nat.add_zero, add_zero]

/-! ## The Mertens sum in terms of odd partial sums -/

theorem sum_moebius_eq_oddPart (n : Nat) :
    ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.moebius k = oddPart n - oddPart (n / 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [oddPart]
    · simp [oddPart, Finset.sum_range_succ]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hih : ∑ k' ∈ Finset.range (k + 1), ArithmeticFunction.moebius k'
          = oddPart k - oddPart (k / 2) := ih k (by omega)
      have hO1 : oddPart ((k + 1 + 1) / 2) = oddPart (k / 2) +
          (if Even (k / 2) then ArithmeticFunction.moebius (k / 2 + 1) else 0) := by
        rw [show (k + 1 + 1) / 2 = k / 2 + 1 by
          rw [show k + 1 + 1 = k + 2 by ring]
          exact Nat.add_div_right k (by decide)]
        exact oddPart_succ (k / 2)
      rw [hih, oddPart_two k, hO1]
      rcases Nat.even_or_odd k with hk | hk
      · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := even_iff_two_dvd.mp hk
        rw [ht] at *
        rw [div2_two_mul_add_one, div2_two_mul]
        rw [show 2 * t + 2 = 2 * (t + 1) by ring, moebius_two_mul (t + 1)]
        by_cases het : Even t
        · rw [if_pos (odd_succ_of_even het), if_pos het]
          ring
        · rw [if_neg (not_odd_succ_of_not_even het), if_neg het]
          ring
      · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 :=
          ⟨k / 2, (Nat.two_mul_div_two_add_one_of_odd hk).symm⟩
        rw [ht] at *
        rw [div2_two_mul_add_one_add_one, div2_two_mul_add_one]
        rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by ring]
        rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, moebius_two_mul (t + 1)]
        by_cases het : Even t
        · rw [if_pos (odd_succ_of_even het), if_pos het]
          ring
        · rw [if_neg (not_odd_succ_of_not_even het), if_neg het]
          ring

/-! ## The odd tail -/

/-- Number of odd `k` with `n / 2 < k ≤ n`. -/
def tailCount (n : Nat) : Nat := (n + 1) / 2 - (n / 2 + 1) / 2

/-- The least odd `k` with `n / 2 < k`. -/
def tailStart (n : Nat) : Nat := 2 * ((n / 2 + 1) / 2) + 1

theorem tailCount_le (n : Nat) : (n / 2 + 1) / 2 ≤ (n + 1) / 2 := by
  have h : n / 2 ≤ n := Nat.div_le_self n 2
  exact Nat.div_le_div_right (by omega)

/-- The Mertens value as a stride-two sum over the odd numbers above `n / 2`. -/
def impl (n : Nat) : Int :=
  ∑ j ∈ Finset.range (tailCount n), moebiusByFactors (tailStart n + 2 * j)

theorem impl_eq_oddPart_sub (n : Nat) : impl n = oddPart n - oddPart (n / 2) := by
  have hc : (n / 2 + 1) / 2 ≤ (n + 1) / 2 := tailCount_le n
  have hsum : ∑ j ∈ Finset.range (tailCount n),
        ArithmeticFunction.moebius (2 * ((n / 2 + 1) / 2 + j) + 1)
      = ∑ j ∈ Finset.range (tailCount n), ArithmeticFunction.moebius (tailStart n + 2 * j) :=
    Finset.sum_congr rfl (fun j _ => by
      rw [show 2 * ((n / 2 + 1) / 2 + j) + 1 = tailStart n + 2 * j by
        unfold tailStart
        ring])
  unfold impl oddPart
  rw [Finset.sum_congr rfl (fun j _ => moebiusByFactors_eq (tailStart n + 2 * j))]
  rw [← hsum]
  rw [show (n + 1) / 2 = (n / 2 + 1) / 2 + tailCount n by
    unfold tailCount
    exact (Nat.add_sub_of_le hc).symm]
  rw [Finset.sum_range_add]
  rw [add_comm, add_sub_cancel_left]

theorem impl_correct : ∀ n, impl n = mertensSpec n := by
  intro n
  rw [impl_eq_oddPart_sub n, ← sum_moebius_eq_oddPart n]
  rfl

end Submission
