import Spec
import DisplacementPeriod

/-! Exact preperiods and periods for the two small-ring exceptions. -/

namespace Workbench.Rule110SmallRings

open Workbench.ReturnTime

def seed4 : List Bool := [false, true, true, false]

def seed8 : List Bool := [false, true, true, false, true, true, true, false]

private def first4 : List Bool := [true, true, true, false]

private def second4 : List Bool := [true, false, true, true]

/-- The same update and iteration as the frozen list specification. -/
theorem iterate_stepRow_eq_iterRow (t : Nat) (row : List Bool) :
    iterate stepRow t row = iterRow t row := by
  induction t generalizing row with
  | zero => rfl
  | succ t ih =>
    change stepRow (iterate stepRow t row) = iterRow t (stepRow row)
    rw [← iterate_commutes stepRow stepRow (fun _ => rfl) t row, ih]

def ExactCycle (row : List Bool) (entry period : Nat) : Prop :=
  LeastReturn stepRow (iterate stepRow entry row) period ∧
    ∀ i : Nat, i < entry → ∀ t : Nat, 0 < t →
      iterate stepRow t (iterate stepRow i row) ≠ iterate stepRow i row

private theorem width4_tail (t : Nat) :
    iterate stepRow (t + 1) seed4 = first4 ∨ iterate stepRow (t + 1) seed4 = second4 := by
  induction t with
  | zero => exact Or.inl (by decide)
  | succ t ih =>
    change stepRow (iterate stepRow (t + 1) seed4) = first4 ∨
      stepRow (iterate stepRow (t + 1) seed4) = second4
    rcases ih with h | h
    · exact Or.inr (by simpa only [h] using (show stepRow first4 = second4 by decide))
    · exact Or.inl (by simpa only [h] using (show stepRow second4 = first4 by decide))

theorem width4_exact_cycle : ExactCycle seed4 1 2 := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
  · intro t positive short
    have h : t = 1 := by omega
    subst t
    decide
  · intro i hi t ht
    have h : i = 0 := by omega
    subst i
    change iterate stepRow t seed4 ≠ seed4
    have pred : t - 1 + 1 = t := by omega
    intro returns
    rcases width4_tail (t - 1) with first | second
    · rw [pred] at first
      exact (show first4 ≠ seed4 by decide) (first.symm.trans returns)
    · rw [pred] at second
      exact (show second4 ≠ seed4 by decide) (second.symm.trans returns)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem width8_exact_cycle : ExactCycle seed8 0 16 := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
  · intro t positive short
    have h : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨
        t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i hi
    omega

end Workbench.Rule110SmallRings
