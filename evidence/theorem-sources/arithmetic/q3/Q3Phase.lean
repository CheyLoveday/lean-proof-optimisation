import Q3Decoder

set_option maxRecDepth 100000

namespace Q3RegularDecoder

open R110CoupledCarryProbe
open FusedH3
open Q3Decoder

theorem compact_phase (n i : Nat) (hn : 0 < n) :
    compact n i % (6 * n) = i % n + 3 * n * ((i / n) % 2) := by
  let d := i / (2 * n)
  have hsplit : i / n / 2 = d := by
    dsimp [d]
    rw [Nat.mul_comm 2 n, Nat.div_div_eq_div_mul]
  have hdec := Nat.div_add_mod (i / n) 2
  have hpar : (i / n) % 2 = 0 ∨ (i / n) % 2 = 1 := by omega
  cases hpar with
  | inl he =>
    have hq : i / n = 2 * d := by rw [hsplit] at hdec; omega
    have hr : compact n i = i % n + 6 * n * d := by
      unfold compact
      rw [hq]
      ac_rfl
    rw [he, Nat.mul_zero, Nat.add_zero, hr, Nat.add_mul_mod_self_left]
    have hrem : i % n < n := Nat.mod_lt _ hn
    apply Nat.mod_eq_of_lt
    omega
  | inr ho =>
    have hq : i / n = 2 * d + 1 := by rw [hsplit] at hdec; omega
    have hr : compact n i = i % n + 3 * n + 6 * n * d := by
      unfold compact
      rw [hq, Nat.mul_add, Nat.mul_one]
      ac_rfl
    rw [ho, Nat.mul_one, hr, Nat.add_mul_mod_self_left]
    have hrem : i % n < n := Nat.mod_lt _ hn
    apply Nat.mod_eq_of_lt
    omega

#print axioms compact_phase

end Q3RegularDecoder
