import Spec
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Prime counting from a running factorial

`impl n` walks the odd integers `k = 3, 5, …, ≤ n` keeping `f = (k-1)!` in an
accumulator and adds `1` exactly when `k` does not divide `f`:

* for a prime `p`, no factor of `(p-1)!` is divisible by `p`, so `p ∤ (p-1)!`;
* for an odd composite `k ≥ 9`, `k = a * b` with `2 ≤ a, b ≤ k-1` distinct (or
  `k = a²` with `a ≥ 3`, where `a` and `2a` are distinct factors of `(k-1)!`),
  so `k ∣ (k-1)!`.

The prime `2` is added separately.  The whole computation is one structural
recursion whose steps use only kernel-primitive `Nat` operations (`Nat.mul`,
`Nat.add`, `Nat.mod`, `Nat.div`, `Nat.rec`): no sieve, no bitmask, no prime
list, no per-number trial division, and no `if`/`min`/`decide` inside the loop
(those cost an order of magnitude more per kernel step than primitive `Nat`
operations).  Values at `n = 50, 100, 150, 300, 600, 1000` are kernel-checked by
`Check.lean`; see `NOTES.md` for the measured replay cost and its model.
-/

namespace Submission

/-- `ind k f` is `1` when `f = (k-1)!` and `k` is an odd prime, and `0` for odd
composite `k ≥ 3`: it is `(f % k) / (f % k)`, i.e. `1` exactly when the residue
is nonzero, and `0 / 0 = 0` otherwise. -/
def ind (k f : Nat) : Nat := (f % k) / (f % k)

/-- `go a f m` counts the primes among `a, a+2, …, a+2(m-1)`, given `f = (a-1)!`
and `a` odd. -/
def go (a f : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => ind a f + go (a + 2) (f * a * (a + 1)) m

/-- The number of primes at most `n`. -/
def impl (n : Nat) : Nat := (if 2 ≤ n then 1 else 0) + go 3 2 ((n - 1) / 2)

/-! ### A product of two distinct factors divides a factorial -/

/-- Two distinct factors `a < b` of a factorial: `a * b ∣ m !` when `b ≤ m`. -/
theorem mul_dvd_factorial_lt {a b : Nat} (ha : 1 ≤ a) (hlt : a < b) :
    ∀ {m : Nat}, b ≤ m → a * b ∣ Nat.factorial m
  | 0, h => by omega
  | (m + 1), h => by
    rcases Nat.lt_or_ge b (m + 1) with h1 | h1
    · have ih := mul_dvd_factorial_lt ha hlt (m := m) (by omega)
      rw [Nat.factorial_succ]
      exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)
    · have hb : b = m + 1 := by omega
      have ham : a ≤ m := by omega
      have h2 : a ∣ Nat.factorial m := Nat.dvd_factorial (by omega) ham
      rw [Nat.factorial_succ, ← hb, Nat.mul_comm a b]
      exact Nat.mul_dvd_mul_left b h2

/-- The product of two distinct positive integers divides `m !` when both are `≤ m`. -/
theorem mul_dvd_factorial {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) {m : Nat}
    (ham : a ≤ m) (hbm : b ≤ m) : a * b ∣ Nat.factorial m := by
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact mul_dvd_factorial_lt ha hlt hbm
  · rw [Nat.mul_comm]
    exact mul_dvd_factorial_lt hb hgt ham

/-- A prime does not divide the factorial of a smaller number. -/
theorem prime_not_dvd_factorial {p : Nat} (hp : p.Prime) :
    ∀ {n : Nat}, n < p → ¬ p ∣ Nat.factorial n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    rw [Nat.factorial_zero] at h
    exact hp.ne_one (Nat.dvd_one.mp h)
  | succ n ih =>
    intro hn h
    rw [Nat.factorial_succ] at h
    rcases (hp.dvd_mul).mp h with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

/-! ### The indicator -/

/-- Odd composite `k ≥ 3` (so `k ≥ 9`) divides `(k-1)!`. -/
theorem composite_dvd_factorial {k : Nat} (hk : 3 ≤ k) (hodd : Odd k) (hp : ¬ k.Prime) :
    k ∣ Nat.factorial (k - 1) := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ k)).mp hp
  have ha2 : 2 ≤ a := by rcases a with _ | _ | a <;> omega
  have hb2 : 2 ≤ b := by rcases b with _ | _ | b <;> omega
  rcases eq_or_ne a b with heq | hne
  · -- `k = a * a` with `a ≥ 3`: the distinct factors `a` and `2 * a` are both `≤ k - 1`
    subst heq
    have ha3 : 3 ≤ a := by
      rcases Nat.lt_or_ge 2 a with h | h
      · omega
      · have h2 : a = 2 := by omega
        subst h2
        obtain ⟨c, hc⟩ := hodd
        omega
    have hsq : 2 * a ≤ a * a - 1 := by
      have h2 : 3 * a ≤ a * a := Nat.mul_le_mul_right a ha3
      omega
    have h1 : a * (2 * a) ∣ Nat.factorial (k - 1) :=
      mul_dvd_factorial (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 : a * a ∣ a * (2 * a) := ⟨2, by ring⟩
    rw [← hab] at h1 ⊢
    exact Nat.dvd_trans h2 h1
  · rw [← hab]
    exact mul_dvd_factorial (by omega) (by omega) hne (by omega) (by omega)

theorem ind_eq {k f : Nat} (hk : 3 ≤ k) (hodd : Odd k) (hf : f = Nat.factorial (k - 1)) :
    ind k f = if k.Prime then 1 else 0 := by
  subst hf
  by_cases hp : k.Prime
  · have hne : Nat.factorial (k - 1) % k ≠ 0 := by
      intro h0
      exact prime_not_dvd_factorial hp (by omega) (Nat.dvd_of_mod_eq_zero h0)
    rw [if_pos hp, ind, Nat.div_self (Nat.pos_of_ne_zero hne)]
  · have hdvd : k ∣ Nat.factorial (k - 1) := composite_dvd_factorial hk hodd hp
    rw [if_neg hp, ind, Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.zero_div]

/-! ### The loop invariant -/

theorem odd_add_two {a : Nat} (h : Odd a) : Odd (a + 2) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c + 1, by omega⟩

theorem go_eq (m a f : Nat) (ha : 3 ≤ a) (hodd : Odd a) (hf : f = Nat.factorial (a - 1)) :
    go a f m = ∑ j ∈ Finset.range m, (if (a + 2 * j).Prime then 1 else 0) := by
  induction m generalizing a f with
  | zero => simp [go]
  | succ m ih =>
    have hf' : f * a * (a + 1) = Nat.factorial ((a + 2) - 1) := by
      rw [hf, show (a + 2) - 1 = a + 1 from by omega]
      have h1 : a * Nat.factorial (a - 1) = Nat.factorial a :=
        Nat.mul_factorial_pred (by omega)
      have h2 : (a + 1) * Nat.factorial a = Nat.factorial (a + 1) :=
        Nat.mul_factorial_pred (by omega)
      rw [show Nat.factorial (a - 1) * a * (a + 1)
        = (a + 1) * (a * Nat.factorial (a - 1)) from by ring, h1, h2]
    rw [show go a f (m + 1) = ind a f + go (a + 2) (f * a * (a + 1)) m from rfl,
      ih (a + 2) (f * a * (a + 1)) (by omega) (odd_add_two hodd) hf', ind_eq ha hodd hf,
      Finset.sum_range_succ']
    have hstep : ∀ j : Nat, (if (a + 2 * (j + 1)).Prime then 1 else 0)
        = (if (a + 2 + 2 * j).Prime then 1 else 0) := by
      intro j
      rw [show a + 2 * (j + 1) = a + 2 + 2 * j from by ring]
    rw [Finset.sum_congr rfl fun j _ => hstep j]
    rw [show a + 2 * 0 = a from by ring]
    omega

/-! ### Bridging to the prime-counting function -/

theorem primesLE_eq_filter_primes (n : Nat) :
    Nat.primesLE n = (Finset.range (n + 1)).filter Nat.Prime :=
  rfl

/-- The primes at most `n` are `2` together with the odd primes `2j+3`, `j < (n-1)/2`. -/
theorem filter_primes_eq (n : Nat) (hn : 2 ≤ n) :
    (Finset.range (n + 1)).filter Nat.Prime
      = insert 2 (((Finset.range ((n - 1) / 2)).filter (fun j => (2 * j + 3).Prime)).image
          (fun j => 2 * j + 3)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hk, hkp⟩
    rcases eq_or_ne k 2 with h2 | hne
    · exact Or.inl h2
    · right
      have hodd : Odd k := hkp.odd_of_ne_two hne
      have hk2 : 2 ≤ k := hkp.two_le
      obtain ⟨c, hc⟩ := hodd
      refine ⟨c - 1, ⟨?_, ?_⟩, by omega⟩
      · omega
      · rw [show 2 * (c - 1) + 3 = k from by omega]
        exact hkp
  · rintro (h2 | ⟨j, ⟨hj, hjp⟩, hjk⟩)
    · exact ⟨by omega, h2 ▸ Nat.prime_two⟩
    · refine ⟨by omega, hjk ▸ hjp⟩

theorem impl_correct : ∀ n, impl n = primeCountSpec n := by
  intro n
  rw [primeCountSpec, ← Nat.primesLE_card_eq_primeCounting, primesLE_eq_filter_primes]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- `n ≤ 1`: both sides vanish
    have h1 : (n - 1) / 2 = 0 := by omega
    have h2 : (Finset.range (n + 1)).filter Nat.Prime = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have := hk.2.two_le
      omega
    rw [impl, if_neg (by omega), h1, h2]
    simp [go]
  · have hnotmem : 2 ∉ ((Finset.range ((n - 1) / 2)).filter
        (fun j => (2 * j + 3).Prime)).image (fun j => 2 * j + 3) := by
      rw [Finset.mem_image]
      rintro ⟨j, hj, hjeq⟩
      rw [Finset.mem_filter] at hj
      have h2 := hj.2.two_le
      omega
    have hinj : Function.Injective (fun j : Nat => 2 * j + 3) := by
      intro x y hxy
      simp only at hxy
      omega
    rw [impl, if_pos hn, filter_primes_eq n hn, Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ hinj, Finset.card_filter,
      go_eq ((n - 1) / 2) 3 2 (by omega) ⟨1, rfl⟩ (by rfl)]
    rw [Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm 3 (2 * j)]), Nat.add_comm 1]

end Submission
