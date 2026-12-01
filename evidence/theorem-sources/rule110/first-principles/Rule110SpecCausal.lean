import Rule110CausalCones

/-!
# Rule 110: causal cones for the locked 256-cell `Spec.iterRow`

A 256-cell list is lifted to a 256-periodic row on `Int`.  The lift commutes
with `Spec.stepRow`, so the arbitrary-depth infinite-lattice theorem applies
verbatim to the official cyclic dynamics.  No executable candidate or frozen
submission declaration is involved.
-/

namespace Rule110SpecCausal

open Rule110Causal

/-- Periodic integer lift of a packed-width list row. -/
def lift256 (row : List Bool) (j : Int) : Bool :=
  row.getD (j % 256).toNat false

@[simp] theorem length_stepRow (row : List Bool) : (stepRow row).length = row.length := by
  simp [stepRow]

/-- Cellwise reading of one official list update. -/
theorem getD_stepRow (row : List Bool) (i : Nat) :
    (stepRow row).getD i false =
      if i < row.length then
        rule110 (row.getD ((i + row.length - 1) % row.length) false)
                (row.getD i false) (row.getD ((i + 1) % row.length) false)
      else false := by
  by_cases h : i < row.length
  · rw [List.getD_eq_getElem?_getD]; simp [stepRow, h]
  · have hlen : (stepRow row).length ≤ i := by rw [length_stepRow]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none, if_neg h]

/-- One official cyclic update is exactly the infinite Rule 110 update on the
periodic lift. -/
theorem lift256_stepRow (row : List Bool) (hlen : row.length = 256) :
    lift256 (stepRow row) = step (lift256 row) := by
  funext j
  have hk : (j % 256).toNat < 256 := by omega
  simp only [lift256, step, getD_stepRow, hlen, if_pos hk]
  simp only [
    show (j % 256).toNat + 256 - 1 = (j % 256).toNat + 255 by omega,
    show ((j - 1) % 256).toNat = ((j % 256).toNat + 255) % 256 by omega,
    show ((j + 1) % 256).toNat = ((j % 256).toNat + 1) % 256 by omega]

/-- Rule 110 evolution commutes with its own one-step map. -/
theorem evolve_step (t : Nat) (x : Row) : evolve t (step x) = step (evolve t x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [evolve, ih]

/-- Lift all `t` official iterations, not merely the explicit three-step macro. -/
theorem lift256_iterRow (t : Nat) (row : List Bool) (hlen : row.length = 256) :
    lift256 (iterRow t row) = evolve t (lift256 row) := by
  induction t generalizing row with
  | zero => rfl
  | succ t ih =>
      rw [show iterRow (t + 1) row = iterRow t (stepRow row) by rfl]
      rw [ih (stepRow row) (by rw [length_stepRow, hlen])]
      rw [lift256_stepRow row hlen, evolve_step]
      rfl

/-- Agreement on a periodic lifted backward window forces agreement after an
arbitrary number of actual `Spec.iterRow` updates. -/
theorem lift256_iterRow_eq_of_window (t : Nat) (rowA rowB : List Bool)
    (hlenA : rowA.length = 256) (hlenB : rowB.length = 256) (i : Int)
    (h : ∀ j : Int, i - (leftBound t : Int) ≤ j →
      j ≤ i + (t : Int) → lift256 rowA j = lift256 rowB j) :
    lift256 (iterRow t rowA) i = lift256 (iterRow t rowB) i := by
  rw [lift256_iterRow t rowA hlenA, lift256_iterRow t rowB hlenB]
  exact evolve_local t (lift256 rowA) (lift256 rowB) i h

/-- The same all-depth causal theorem in the official list coordinates. -/
theorem iterRow_getD_eq_of_window (t : Nat) (rowA rowB : List Bool) (k : Nat)
    (hlenA : rowA.length = 256) (hlenB : rowB.length = 256) (hk : k < 256)
    (h : ∀ j : Int, (k : Int) - (leftBound t : Int) ≤ j →
      j ≤ (k : Int) + (t : Int) → lift256 rowA j = lift256 rowB j) :
    (iterRow t rowA).getD k false = (iterRow t rowB).getD k false := by
  have hout := lift256_iterRow_eq_of_window t rowA rowB hlenA hlenB (k : Int) h
  simpa only [lift256, show ((k : Int) % 256).toNat = k by omega] using hout

end Rule110SpecCausal
