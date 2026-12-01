import Spec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cancelling a bounded sum under dilation

The proof splits positive indices into multiples of the dilation factor and
indices free of it. Multiplication by the factor pairs precisely those free
indices whose products stay in range with the multiples divisible by only its
first power. Terms divisible by its square vanish.
-/

open Finset

namespace MertensPrimeWindow

/-- The positive natural indices at most `n`. -/
def positiveRange (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun k => 0 < k)

private theorem mem_positiveRange {k n : ℕ} :
    k ∈ positiveRange n ↔ 0 < k ∧ k ≤ n := by
  rw [positiveRange, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

/-- Unpaired positive indices in the sum with upper endpoint `n`. -/
def primeWindow (p n : ℕ) : Finset ℕ :=
  ((positiveRange n).filter (fun k => ¬ p ∣ k)).filter (fun k => n < p * k)

/-- Dilation pairs cancel and terms divisible by the square vanish. -/
theorem additive_weight_window {A : Type*} [AddCommGroup A]
    (p n : ℕ) (hp : 1 < p) (weight : ℕ → A)
    (hpair : ∀ k, 0 < k → ¬ p ∣ k → weight (p * k) = -weight k)
    (hzero : ∀ k, 0 < k → p * p ∣ k → weight k = 0) :
    (∑ k ∈ positiveRange n, weight k) = ∑ k ∈ primeWindow p n, weight k := by
  have hp0 : 0 < p := lt_trans Nat.zero_lt_one hp
  let base := (positiveRange n).filter (fun k => ¬ p ∣ k)
  let paired := base.filter (fun k => p * k ≤ n)
  let multiples := (positiveRange n).filter (fun k => p ∣ k)
  let once := multiples.filter (fun k => ¬ (p * p) ∣ k)

  -- Multiplication by p bijects the in-range free indices with the once-divisible indices.
  have h_reindex : (∑ k ∈ paired, -weight k) = ∑ k ∈ once, weight k := by
    refine sum_bij (fun k _ => p * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [paired, base, mem_filter, mem_positiveRange] at hk
      obtain ⟨⟨⟨hkpos, _⟩, hkfree⟩, hkbound⟩ := hk
      simp only [once, multiples, mem_filter, mem_positiveRange]
      refine ⟨⟨⟨Nat.mul_pos hp0 hkpos, hkbound⟩, ⟨k, rfl⟩⟩, ?_⟩
      rintro ⟨j, hj⟩
      exact hkfree ⟨j, Nat.eq_of_mul_eq_mul_left hp0 (by simpa only [Nat.mul_assoc] using hj)⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hp0 heq
    · intro y hy
      simp only [once, multiples, mem_filter, mem_positiveRange] at hy
      obtain ⟨⟨⟨hypos, hybound⟩, ⟨k, hk⟩⟩, hyfree⟩ := hy
      subst y
      refine ⟨k, ?_, rfl⟩
      simp only [paired, base, mem_filter, mem_positiveRange]
      refine ⟨⟨⟨Nat.pos_of_mul_pos_left hypos, (Nat.le_mul_of_pos_left k hp0).trans hybound⟩,
        ?_⟩, hybound⟩
      rintro ⟨j, hj⟩
      apply hyfree
      exact ⟨j, by rw [hj, Nat.mul_assoc]⟩
    · intro k hk
      simp only [paired, base, mem_filter, mem_positiveRange] at hk
      exact (hpair k hk.1.1.1 hk.1.2).symm

  have h_once : (∑ k ∈ once, weight k) = ∑ k ∈ multiples, weight k := by
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hnot
    have hkpos := (mem_positiveRange.mp (mem_filter.mp hk).1).1
    apply hzero k hkpos
    by_contra hn
    exact hnot (mem_filter.mpr ⟨hk, hn⟩)
  have h_split : (∑ k ∈ multiples, weight k) + (∑ k ∈ base, weight k) =
      ∑ k ∈ positiveRange n, weight k :=
    sum_filter_add_sum_filter_not (positiveRange n) (fun k => p ∣ k) weight
  have h_base : (∑ k ∈ paired, weight k) + (∑ k ∈ primeWindow p n, weight k) =
      ∑ k ∈ base, weight k := by
    simpa only [not_le, primeWindow, base, paired] using
      (sum_filter_add_sum_filter_not base (fun k => p * k ≤ n) weight)
  rw [← h_split, ← h_base, ← h_once, ← h_reindex, sum_neg_distrib, ← add_assoc,
    neg_add_cancel, zero_add]

/-- The historical Mertens specification equals the unpaired window at any prime. -/
theorem mertensSpec_eq_prime_window (p n : ℕ) (hp : p.Prime) :
    mertensSpec n = ∑ k ∈ primeWindow p n, ArithmeticFunction.moebius k := by
  change (∑ k ∈ range (n + 1), ArithmeticFunction.moebius k) = _
  have h_positive : (∑ k ∈ positiveRange n, ArithmeticFunction.moebius k) =
      ∑ k ∈ range (n + 1), ArithmeticFunction.moebius k := by
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hnot
    have hz : k = 0 := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hne⟩)
    rw [hz, ArithmeticFunction.map_zero]
  rw [← h_positive]
  refine additive_weight_window p n hp.one_lt (fun k => ArithmeticFunction.moebius k) ?_ ?_
  · intro k _ hfree
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hfree), ArithmeticFunction.moebius_apply_prime hp]
    exact neg_one_mul _
  · intro k _ hdiv
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun hsq => (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp hdiv)

end MertensPrimeWindow
