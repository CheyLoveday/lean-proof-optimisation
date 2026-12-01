import Rule110Travelling

/-! Sharp left/right endpoints for the all-depth Rule 110 causal cone. -/
namespace Rule110GlobalDynamics

open Rule110Causal Rule110SpecCausal

/-- Three-step translation extends to arbitrarily many three-step blocks. -/
theorem evolve_three_mul_of_fixed {x : Row} (hx : evolve 3 x = shift 2 x) (q : Nat) :
    evolve (3 * q) x = shift (2 * (q : Int)) x := by
  induction q with
  | zero =>
      funext i
      simp [evolve, shift]
  | succ q ih =>
      calc
        evolve (3 * (q + 1)) x = evolve 3 (evolve (3 * q) x) := by
          rw [show 3 * (q + 1) = 3 * q + 3 by omega, evolve_add]
        _ = evolve 3 (shift (2 * (q : Int)) x) := by rw [ih]
        _ = shift (2 * (q : Int)) (evolve 3 x) := shift_evolve _ _ _
        _ = shift (2 * (q : Int)) (shift 2 x) := by rw [hx]
        _ = shift (2 * ((q + 1 : Nat) : Int)) x := by
          rw [← shift_add]
          congr

/-- The travelling defect after `3q+2` steps transports two sites per block. -/
theorem defect_at_two (q : Nat) :
    evolve (3 * q + 2) (Rule110FirstPrinciples.flipAt phase 0) =
      shift (2 * (q : Int)) wave := by
  calc
    evolve (3 * q + 2) (Rule110FirstPrinciples.flipAt phase 0) =
        evolve (3 * q) (evolve 2 (Rule110FirstPrinciples.flipAt phase 0)) := by
      rw [Nat.add_comm]
      exact evolve_add 2 (3 * q) _
    _ = evolve (3 * q) wave := by rw [wave_two]
    _ = shift (2 * (q : Int)) wave := evolve_three_mul_of_fixed wave_three q

/-- The corresponding background after `3q+2` steps is a translated phase. -/
theorem phase_at_two (q : Nat) :
    evolve (3 * q + 2) phase = shift (2 * (q : Int)) phase := by
  calc
    evolve (3 * q + 2) phase = evolve (3 * q + 2) phase := rfl
    _ = evolve 2 (evolve (3 * q) phase) := evolve_add (3 * q) 2 phase
    _ = evolve 2 (shift (2 * (q : Int)) phase) := by
      rw [evolve_three_mul_of_fixed phase_three q]
    _ = shift (2 * (q : Int)) (evolve 2 phase) := shift_evolve _ _ _
    _ = shift (2 * (q : Int)) phase := by rw [phase_two]

/-- The asymmetric right endpoint is influential after `3q+2` generations. -/
theorem defect_boundary_two (q : Nat) :
    evolve (3 * q + 2) (Rule110FirstPrinciples.flipAt phase 0) (2 * (q : Int) + 2) ≠
      evolve (3 * q + 2) phase (2 * (q : Int) + 2) := by
  rw [defect_at_two, phase_at_two]
  simp [shift, wave, show 2 * (q : Int) + 2 - 2 * (q : Int) = 2 by omega]

/-- The next phase still attains the reduced directional bound. -/
theorem defect_boundary_three (q : Nat) :
    evolve (3 * q + 3) (Rule110FirstPrinciples.flipAt phase 0) (2 * (q : Int) + 2) ≠
      evolve (3 * q + 3) phase (2 * (q : Int) + 2) := by
  rw [show 3 * q + 3 = (3 * q + 2) + 1 by omega]
  change step (evolve (3 * q + 2) (Rule110FirstPrinciples.flipAt phase 0)) (2 * (q : Int) + 2) ≠
    step (evolve (3 * q + 2) phase) (2 * (q : Int) + 2)
  rw [defect_at_two, phase_at_two]
  simp only [shift_step]
  simp [shift, show 2 * (q : Int) + 2 - 2 * (q : Int) = 2 by omega]
  decide

/-- Four steps become the next block, with the exact boundary offset moving right. -/
theorem defect_boundary_four (q : Nat) :
    evolve (3 * q + 4) (Rule110FirstPrinciples.flipAt phase 0) (2 * (q : Int) + 3) ≠
      evolve (3 * q + 4) phase (2 * (q : Int) + 3) := by
  rw [show 3 * q + 4 = (3 * q + 2) + 2 by omega]
  change evolve 2 (evolve (3 * q + 2) (Rule110FirstPrinciples.flipAt phase 0)) (2 * (q : Int) + 3) ≠
    evolve 2 (evolve (3 * q + 2) phase) (2 * (q : Int) + 3)
  rw [defect_at_two, phase_at_two]
  simp only [shift_evolve]
  simp [shift, show 2 * (q : Int) + 3 - 2 * (q : Int) = 3 by omega]
  decide

#check defect_boundary_two
#check defect_boundary_three
#check defect_boundary_four
#check singleOne_boundary
#print axioms defect_boundary_two
#print axioms defect_boundary_three
#print axioms defect_boundary_four
#print axioms singleOne_boundary

end Rule110GlobalDynamics
