import Spec

/-!
# Local lemmas from the 2026-11-17 deep review

This is a small mathematical module, not a complete initializer or weighted
candidate proof. It establishes the actual byte-exponent injectivity and the
local Boolean carry observations used by the larger proposed constructions.
The full block-extraction identities, cyclic modulo packing, final decoding,
and unchanged `Submission.impl_correct` remain outside this module.
-/

namespace DeepReviewLocal

/-- Coprime 64/63 exponents are injective while `j` and `j'` are below a
split width at most 64. This is the collision premise of the first multiply;
it does not by itself prove the complete gather identity. -/
theorem first_product_exponents_injective
    (i i' j j' d : Nat) (hd : d ≤ 64) (hj : j < d) (hj' : j' < d)
    (heq : 64 * i + 63 * j = 64 * i' + 63 * j') : i = i' ∧ j = j' := by
  have hmod := congrArg (fun n : Nat => n % 64) heq
  omega

/-- A natural Boolean value, with no inference on raw packed `Nat`s. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- The local numerator `1 + left + 3*centre + 3*right`. -/
def localSum (l c r : Bool) : Nat := 1 + bit l + 3 * bit c + 3 * bit r

/-- The only incoming carries allowed by shared neighbourhoods: one forces
left and centre to be live. This proposition is not asserted for arbitrary
independent digit lanes. -/
def IncomingAdmissible (l c _r e : Bool) : Prop := e = true → l = true ∧ c = true

/-- The carry state passed to the next digit in base eight. -/
def outgoing (l c r e : Bool) : Bool := decide (localSum l c r + bit e ≥ 8)

/-- Without a carry, bit 2 is exactly the locked local Rule 110 table. -/
theorem rule110_bit2 (l c r : Bool) :
    (localSum l c r).testBit 2 = rule110 l c r := by
  cases l <;> cases c <;> cases r <;> decide

/-- The new base-eight observation: each admissible incoming carry changes 5
  to 6 or 8 to 9. Both transitions preserve bit 2. -/
theorem bit2_stable_under_admissible_carry (l c r e : Bool)
    (h : IncomingAdmissible l c r e) :
    (localSum l c r + bit e).testBit 2 = rule110 l c r := by
  rw [← rule110_bit2]
  cases l <;> cases c <;> cases r <;> cases e <;>
    simp_all [localSum, bit, IncomingAdmissible] <;> decide

/-- The outgoing carry is precisely the `111` neighbourhood, even before the
  shared-source premise is used at the next digit. -/
theorem outgoing_eq_and (l c r e : Bool) (h : IncomingAdmissible l c r e) :
    outgoing l c r e = (l && c && r) := by
  cases l <;> cases c <;> cases r <;> cases e <;>
    simp_all [localSum, bit, outgoing, IncomingAdmissible]

/-- The inductive shared-neighbour step. The next triple's left and centre
are the current centre and right; hence the admissibility invariant propagates
for an arbitrary following right cell. -/
theorem shared_next_incoming_admissible (l c r next e : Bool)
    (h : IncomingAdmissible l c r e) :
    IncomingAdmissible c r next (outgoing l c r e) := by
  cases l <;> cases c <;> cases r <;> cases next <;> cases e <;>
    simp_all [localSum, bit, IncomingAdmissible, outgoing]

/-- An explicit adverse control for an independent digit model. An incoming
carry into an unrelated `001` neighbourhood is correctly ruled out. -/
theorem independent_001_carry_not_admissible :
    ¬ IncomingAdmissible false false true true := by
  simp [IncomingAdmissible]

/-- In fact the observed base-eight lane is unchanged by every shared-source
carry, while its carry state is the unique `111` context. This packages the
two local facts used by an eventual packed-row proof, not that proof itself. -/
theorem shared_guarded_digit_and_carry (l c r e : Bool)
    (h : IncomingAdmissible l c r e) :
    (localSum l c r + bit e).testBit 2 = rule110 l c r ∧
      outgoing l c r e = (l && c && r) :=
  ⟨bit2_stable_under_admissible_carry l c r e h, outgoing_eq_and l c r e h⟩

/-- The all-one base-eight coefficient word before the modular reduction. -/
def ones : Nat → Nat
  | 0 => 0
  | n + 1 => ones n + 8 ^ n

/-- A cyclic rotation adds one copy of the modulus to the uniform word. -/
theorem eight_mul_ones (n : Nat) (hn : 0 < n) :
    8 * ones n = ones n + (8 ^ n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have previous := ih (Nat.succ_pos n)
      simp only [ones, Nat.pow_succ] at previous ⊢
      omega

/-- Every power-of-eight rotation has an explicit multiple-of-the-modulus
error. This formulation avoids numerical overflow and quotient estimation. -/
theorem ones_power_shift (n k : Nat) (hn : 0 < n) :
    ∃ c : Nat, 8 ^ k * ones n = ones n + c * (8 ^ n - 1) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨1 + 8 * c, ?_⟩
    rw [Nat.pow_succ]
    calc
      8 ^ k * 8 * ones n = 8 * (8 ^ k * ones n) := by
        rw [Nat.mul_comm (8 ^ k) 8, Nat.mul_assoc]
      _ = 8 * (ones n + c * (8 ^ n - 1)) := by rw [hc]
      _ = 8 * ones n + 8 * (c * (8 ^ n - 1)) := by rw [Nat.mul_add]
      _ = ones n + (1 + 8 * c) * (8 ^ n - 1) := by
        rw [eight_mul_ones n hn]
        simp only [Nat.add_mul, ← Nat.mul_assoc 8 c (8 ^ n - 1)]
        omega

/-- Rotating the all-one coefficient word preserves its residue. -/
theorem ones_power_shift_mod (n k : Nat) (hn : 0 < n) :
    (8 ^ k * ones n) % (8 ^ n - 1) = ones n % (8 ^ n - 1) := by
  rcases ones_power_shift n k hn with ⟨c, hc⟩
  rw [hc, Nat.mul_comm c (8 ^ n - 1)]
  exact Nat.add_mul_mod_self_left (ones n) (8 ^ n - 1) c

/-- The all-one modular boundary used by q3: multiplying the uniform word by
`3 + B + 3*B^(n-1)` is zero modulo `B^n - 1` for `B = 8`, at every positive
width. In particular, the usual strict coefficient bound is not needed here. -/
theorem all_one_weighted_mod (n : Nat) (hn : 0 < n) :
    (ones n * (3 + 8 + 3 * 8 ^ (n - 1))) % (8 ^ n - 1) = 0 := by
  rcases ones_power_shift n (n - 1) hn with ⟨c, hc⟩
  have hrotate := eight_mul_ones n hn
  have hfactor : ones n * (3 + 8 + 3 * 8 ^ (n - 1)) =
      (2 + 3 * c) * (8 ^ n - 1) := by
    calc
      ones n * (3 + 8 + 3 * 8 ^ (n - 1)) =
          3 * ones n + 8 * ones n + 3 * (8 ^ (n - 1) * ones n) := by
        simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
        omega
      _ = 3 * ones n + (ones n + (8 ^ n - 1)) +
          3 * (ones n + c * (8 ^ n - 1)) := by rw [hrotate, hc]
      _ = 7 * ones n + (1 + 3 * c) * (8 ^ n - 1) := by
        simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc 3 c (8 ^ n - 1)]
        omega
      _ = (2 + 3 * c) * (8 ^ n - 1) := by
        have hseven : 7 * ones n = 8 ^ n - 1 := by omega
        rw [hseven, Nat.add_mul, Nat.add_mul]
        omega
  rw [hfactor, Nat.mul_comm, Nat.mul_mod_right]

#print axioms first_product_exponents_injective
#print axioms rule110_bit2
#print axioms bit2_stable_under_admissible_carry
#print axioms outgoing_eq_and
#print axioms shared_next_incoming_admissible
#print axioms shared_guarded_digit_and_carry
#print axioms all_one_weighted_mod

end DeepReviewLocal
