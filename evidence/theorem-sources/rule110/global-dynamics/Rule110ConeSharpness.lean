import Rule110SharpCone

/-! Sharpness and non-improvability of both causal-cone endpoints. -/
namespace Rule110GlobalDynamics

open Rule110Causal Rule110SpecCausal

/-- Convenient integer-coordinate forms of `leftBound` on block phases. -/
theorem leftBound_two (q : Nat) :
    (leftBound (3 * q + 2) : Int) = 2 * (q : Int) + 2 := by
  have hd : (3 * q + 2) / 3 = q := by omega
  have hm : (3 * q + 2) % 3 = 2 := by omega
  simp [leftBound, hd, hm]

theorem leftBound_three (q : Nat) :
    (leftBound (3 * q + 3) : Int) = 2 * (q : Int) + 2 := by
  have hd : (3 * q + 3) / 3 = q + 1 := by omega
  have hm : (3 * q + 3) % 3 = 0 := by omega
  simp [leftBound, hd, hm]
  omega

theorem leftBound_four (q : Nat) :
    (leftBound (3 * q + 4) : Int) = 2 * (q : Int) + 3 := by
  have hd : (3 * q + 4) / 3 = q + 1 := by omega
  have hm : (3 * q + 4) % 3 = 1 := by omega
  simp [leftBound, hd, hm]
  omega

/-- For every `t`, the reduced endpoint at `+leftBound t` is genuinely influential. -/
theorem reduced_endpoint_influential (t : Nat) :
    evolve t (Rule110FirstPrinciples.flipAt phase 0) (leftBound t : Int) ≠
      evolve t phase (leftBound t : Int) := by
  match t with
  | 0 => decide
  | 1 => decide
  | t + 2 =>
      let q := t / 3
      let r := t % 3
      have hr : r < 3 := Nat.mod_lt t (by decide)
      have ht : 3 * q + r + 2 = t + 2 := by
        have hd := Nat.div_add_mod t 3
        omega
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have ht0 : 3 * q + 0 + 2 = t + 2 := by rw [h0] at ht; exact ht
        rw [← ht0, Nat.add_zero, leftBound_two]
        exact defect_boundary_two q
      · have ht1 : 3 * q + 1 + 2 = t + 2 := by rw [h1] at ht; exact ht
        rw [← ht1, leftBound_three]
        exact defect_boundary_three q
      · have ht2 : 3 * q + 2 + 2 = t + 2 := by rw [h2] at ht; exact ht
        rw [← ht2, leftBound_four]
        exact defect_boundary_four q

/-- Shrinking the reduced left input radius makes the locality claim false. -/
theorem cannot_reduce_left_input_radius (t r : Nat) (hr : r < leftBound t) :
    ¬ LocalRadius (evolve t) r t := by
  intro hlocal
  apply reduced_endpoint_influential t
  apply hlocal
  intro j hj1 hj2
  simp [Rule110FirstPrinciples.flipAt, show j ≠ 0 by omega]

/-- The ordinary left endpoint at `-t` carries a one-bit defect at every depth. -/
theorem ordinary_endpoint_influential (t : Nat) :
    evolve t singleOne (-(t : Int)) ≠ evolve t (fun _ : Int => false) (-(t : Int)) := by
  rw [singleOne_boundary, evolve_zero_row]
  decide

/-- Shrinking the ordinary right input radius also defeats a window equality. -/
theorem cannot_reduce_right_input_radius (t r : Nat) (hr : r < t) :
    ¬ LocalRadius (evolve t) (leftBound t) r := by
  intro hlocal
  have hactual := singleOne_boundary t
  rw [hlocal singleOne (fun _ : Int => false) (-(t : Int))
    (by
      intro j hj1 hj2
      simp [singleOne, show j ≠ 0 by omega]), evolve_zero_row] at hactual
  contradiction

/-- The all-depth asymmetric cone and both of its non-improvement properties. -/
theorem sharp_asymmetric_cone (t : Nat) :
    LocalRadius (evolve t) (leftBound t) t ∧
      (∀ r : Nat, r < leftBound t → ¬ LocalRadius (evolve t) r t) ∧
      (∀ r : Nat, r < t → ¬ LocalRadius (evolve t) (leftBound t) r) := by
  refine ⟨evolve_local t, ?_, ?_⟩
  · intro r hr
    exact cannot_reduce_left_input_radius t r hr
  · intro r hr
    exact cannot_reduce_right_input_radius t r hr

#check sharp_asymmetric_cone
#print axioms sharp_asymmetric_cone
#check cannot_reduce_left_input_radius
#check ordinary_endpoint_influential
#check cannot_reduce_right_input_radius
#print axioms reduced_endpoint_influential
#print axioms cannot_reduce_left_input_radius
#print axioms ordinary_endpoint_influential
#print axioms cannot_reduce_right_input_radius

end Rule110GlobalDynamics
