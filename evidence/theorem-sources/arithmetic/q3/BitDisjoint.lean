import Spec

namespace FusedH3

theorem add_one_testBit_zero (x : Nat) (h : x.testBit 0 = false) :
    (x + 1).testBit 0 = true := by
  have hm : x % 2 = 0 := by simpa [Nat.testBit] using h
  simp [Nat.testBit]
  omega

theorem add_one_testBit_ne_zero (x : Nat) (h : x.testBit 0 = false)
    (p : Nat) (hp : 0 < p) : (x + 1).testBit p = x.testBit p := by
  have hm : x % 2 = 0 := by simpa [Nat.testBit] using h
  have hx : x + 1 = 2 ^ 1 * (x / 2) + 1 := by
    calc
      x + 1 = (2 * (x / 2) + x % 2) + 1 := by rw [Nat.div_add_mod]
      _ = 2 ^ 1 * (x / 2) + 1 := by simp [hm]
  rw [hx, Nat.testBit_two_pow_mul_add (x / 2) (by decide)]
  simp only [show ¬p < 1 by omega, if_false]
  simpa [Nat.sub_add_cancel hp] using (Nat.testBit_add_one x (p - 1)).symm

theorem add_pow_testBit_same (x : Nat) (q : Nat) (h : x.testBit q = false) :
    (x + 2 ^ q).testBit q = true := by
  have hb : (x / 2 ^ q).testBit 0 = false := by
    rw [Nat.testBit_div_two_pow]
    simpa using h
  have hm : x % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have heq : x + 2 ^ q = 2 ^ q * (x / 2 ^ q + 1) + x % 2 ^ q := by
    have hdiv := Nat.div_add_mod x (2 ^ q)
    calc
      x + 2 ^ q = 2 ^ q * (x / 2 ^ q) + x % 2 ^ q + 2 ^ q := by
        rw [Nat.div_add_mod]
      _ = 2 ^ q * (x / 2 ^ q + 1) + x % 2 ^ q := by
        rw [Nat.mul_add]
        ac_rfl
  rw [heq, Nat.testBit_two_pow_mul_add (x / 2 ^ q + 1) hm]
  simpa using add_one_testBit_zero (x / 2 ^ q) hb

theorem add_pow_testBit_ne (x : Nat) (p q : Nat)
    (h : x.testBit q = false) (hp : p ≠ q) :
    (x + 2 ^ q).testBit p = x.testBit p := by
  have hb : (x / 2 ^ q).testBit 0 = false := by
    rw [Nat.testBit_div_two_pow]
    simpa using h
  have hm : x % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have heq : x + 2 ^ q = 2 ^ q * (x / 2 ^ q + 1) + x % 2 ^ q := by
    have hdiv := Nat.div_add_mod x (2 ^ q)
    calc
      x + 2 ^ q = 2 ^ q * (x / 2 ^ q) + x % 2 ^ q + 2 ^ q := by
        rw [Nat.div_add_mod]
      _ = 2 ^ q * (x / 2 ^ q + 1) + x % 2 ^ q := by
        rw [Nat.mul_add]
        ac_rfl
  rcases Nat.lt_or_ge p q with hl | hg
  · rw [heq, Nat.testBit_two_pow_mul_add (x / 2 ^ q + 1) hm]
    simp [hl, Nat.testBit_mod_two_pow]
  · have hpq : q < p := by omega
    rw [heq, Nat.testBit_two_pow_mul_add (x / 2 ^ q + 1) hm]
    simp only [show ¬p < q by omega, if_false]
    rw [add_one_testBit_ne_zero (x / 2 ^ q) hb (p - q) (by omega)]
    rw [Nat.testBit_div_two_pow]
    congr 1
    omega

end FusedH3

namespace FusedH3

/-- A finite sparse sum of bit-plane coefficients, not yet assuming that
coefficients are already arranged in the eventual output positions. -/
def sparseSum (exponent coeff : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sparseSum exponent coeff n + coeff n * 2 ^ exponent n

/-- The single set bit of the natural number one. -/
theorem one_testBit (q : Nat) : (1 : Nat).testBit q = decide (q = 0) := by
  cases q with
  | zero => rw [Nat.testBit_zero]; decide
  | succ q =>
    rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
    simp

/-- A power of two is precisely the bit at its exponent. -/
theorem two_pow_testBit (e p : Nat) : (2 ^ e).testBit p = decide (e = p) := by
  rw [show 2 ^ e = 2 ^ e * 1 by simp, Nat.testBit_two_pow_mul]
  by_cases hp : e ≤ p
  · by_cases hep : e = p
    · subst p
      simp
    · have hpos : 0 < p - e := by omega
      have hnz : p - e ≠ 0 := by omega
      have hnn : (1 : Nat).testBit (p - e) = false := by
        rw [one_testBit]
        simp [hnz]
      simp [hp, hnn, hep]
  · have hnp : ¬e = p := by omega
    simp [hp, hnp]

/-- Nonzero coefficients in a sparse product have uniqueness certificates. -/
theorem sparseSum_testBit (exponent coeff : Nat → Nat) (n : Nat)
    (hinj : ∀ i j : Nat, i < n → j < n → exponent i = exponent j → i = j)
    (hcoef : ∀ i : Nat, coeff i ≤ 1) (p : Nat) :
    (sparseSum exponent coeff n).testBit p = true ↔
      ∃ i, i < n ∧ exponent i = p ∧ coeff i = 1 := by
  induction n generalizing p with
  | zero => simp [sparseSum]
  | succ n ih =>
      have hinj' : ∀ i j, i < n → j < n → exponent i = exponent j → i = j := by
        intro i j hi hj heq
        exact hinj i j (by omega) (by omega) heq
      have hnew : ∀ k < n, exponent k ≠ exponent n := by
        intro k hk heq
        have hk_eq : k = n := hinj k n (by omega) (Nat.lt_succ_self n) heq
        exact Nat.ne_of_lt hk hk_eq
      have hzero : (sparseSum exponent coeff n).testBit (exponent n) = false := by
        by_cases hpos : (sparseSum exponent coeff n).testBit (exponent n) = true
        · exfalso
          have hpr := (ih hinj' (exponent n)).1 hpos
          rcases hpr with ⟨k, hk, heq, hc⟩
          exact (hnew k hk) heq
        · simp [hpos]
      cases hc : coeff n with
      | zero =>
        simp only [sparseSum, hc, Nat.zero_mul, Nat.add_zero]
        constructor
        · intro hbit
          rcases (ih hinj' p).1 hbit with ⟨k, hk, heq, hck⟩
          exact ⟨k, by omega, heq, hck⟩
        · rintro ⟨k, hk, heq, hck⟩
          have hk' : k < n := by
            have hnot_succ : ¬ k = n := by
              intro hkn
              subst k
              simp [hc] at hck
            omega
          exact (ih hinj' p).2 ⟨k, hk', heq, hck⟩
      | succ c =>
        have hbound := hcoef n
        have hc : c = 0 := by omega
        subst c
        have hOne : coeff n = 1 := by omega
        by_cases hep : exponent n = p
        · subst p
          rw [sparseSum, hOne, Nat.one_mul, add_pow_testBit_same _ _ hzero]
          constructor
          · intro _
            exact ⟨n, Nat.lt_succ_self n, rfl, hOne⟩
          · intro _
            rfl
        · rw [sparseSum, hOne, Nat.one_mul]
          rw [add_pow_testBit_ne _ _ _ hzero (Ne.symm hep)]
          constructor
          · intro hbit
            rcases (ih hinj' p).1 hbit with ⟨k, hk, heq, hck⟩
            exact ⟨k, by omega, heq, hck⟩
          · rintro ⟨k, hk, heq, hck⟩
            have hk' : k < n := by
              have hnot_succ : ¬ k = n := by
                intro hkn
                subst k
                exact hep heq
              omega
            exact (ih hinj' p).2 ⟨k, hk', heq, hck⟩

/-- A bit represented as a natural-number coefficient. -/
def bitCoeff (f : Nat → Bool) (i : Nat) : Nat := if f i then 1 else 0

theorem bitCoeff_le_one (f : Nat → Bool) (i : Nat) : bitCoeff f i ≤ 1 := by
  by_cases h : f i = true <;> simp [bitCoeff, h]

/-- Characterize the support of a sparse Boolean word. -/
theorem sparseSum_bool_testBit (exponent : Nat → Nat) (f : Nat → Bool) (n : Nat)
    (hinj : ∀ i j : Nat, i < n → j < n → exponent i = exponent j → i = j)
    (p : Nat) :
    (sparseSum exponent (bitCoeff f) n).testBit p = true ↔
      ∃ i, i < n ∧ exponent i = p ∧ f i = true := by
  rw [sparseSum_testBit exponent (bitCoeff f) n hinj (bitCoeff_le_one f) p]
  apply exists_congr
  intro i
  simp only [bitCoeff]
  split <;> simp_all

theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

end FusedH3
