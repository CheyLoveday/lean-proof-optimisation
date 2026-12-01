import Rule110LocalCalculus

/-!
# Rule 110: exact finite memory of a one-cell defect

One flipped cell survives both one and two complete updates, but an explicit
three-step collision shows that no stronger unconditional persistence claim is
possible.  The three-step certificate is checked both for the packed cyclic
transition and for the locked list-based `Spec.iterRow` semantics.
-/

namespace Rule110Damage

set_option maxRecDepth 100000

open Rule110FirstPrinciples

/-- Scalar two-step map on a five-cell input window. -/
def twoStepCenter (a b c d e : Bool) : Bool :=
  rule110 (rule110 a b c) (rule110 b c d) (rule110 c d e)

/-- Among the five outputs reachable in two steps, at least one detects a
flip of the middle input.  This is a complete 512-context finite proof. -/
theorem local_one_flip_survives_two (a b c d e f g h i : Bool) :
    twoStepCenter a b c d e ≠ twoStepCenter a b c d (!e) ∨
    twoStepCenter b c d e f ≠ twoStepCenter b c d (!e) f ∨
    twoStepCenter c d e f g ≠ twoStepCenter c d (!e) f g ∨
    twoStepCenter d e f g h ≠ twoStepCenter d (!e) f g h ∨
    twoStepCenter e f g h i ≠ twoStepCenter (!e) f g h i := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    cases f <;> cases g <;> cases h <;> cases i <;> decide

/-- Unfold two infinite-lattice updates into one five-cell scalar map. -/
theorem stepInfinite_two (x : InfiniteRow) (i : Int) :
    stepInfinite (stepInfinite x) i =
      twoStepCenter (x (i - 2)) (x (i - 1)) (x i) (x (i + 1)) (x (i + 2)) := by
  simp [stepInfinite, twoStepCenter,
    show i - 1 - 1 = i - 2 by omega, show i + 1 + 1 = i + 2 by omega]

/-- A single-cell defect survives two updates on every infinite row.  At least
one of the five positions in its radius-two forward cone still differs. -/
theorem one_flip_persists_two_global (x : InfiniteRow) (j : Int) :
    stepInfinite (stepInfinite x) (j - 2) ≠
        stepInfinite (stepInfinite (flipAt x j)) (j - 2) ∨
    stepInfinite (stepInfinite x) (j - 1) ≠
        stepInfinite (stepInfinite (flipAt x j)) (j - 1) ∨
    stepInfinite (stepInfinite x) j ≠
        stepInfinite (stepInfinite (flipAt x j)) j ∨
    stepInfinite (stepInfinite x) (j + 1) ≠
        stepInfinite (stepInfinite (flipAt x j)) (j + 1) ∨
    stepInfinite (stepInfinite x) (j + 2) ≠
        stepInfinite (stepInfinite (flipAt x j)) (j + 2) := by
  have h := local_one_flip_survives_two
    (x (j - 4)) (x (j - 3)) (x (j - 2)) (x (j - 1)) (x j)
    (x (j + 1)) (x (j + 2)) (x (j + 3)) (x (j + 4))
  simpa [stepInfinite_two, flipAt,
    show j - 2 - 2 = j - 4 by omega, show j - 2 - 1 = j - 3 by omega,
    show j - 2 + 1 = j - 1 by omega, show j - 1 - 2 = j - 3 by omega,
    show j - 1 - 1 = j - 2 by omega, show j - 1 + 2 = j + 1 by omega,
    show j + 1 - 2 = j - 1 by omega, show j + 1 + 1 = j + 2 by omega,
    show j + 1 + 2 = j + 3 by omega, show j + 2 - 1 = j + 1 by omega,
    show j + 2 + 1 = j + 3 by omega, show j + 2 + 2 = j + 4 by omega,
    show j - 4 ≠ j by omega, show j - 3 ≠ j by omega,
    show j - 2 ≠ j by omega, show j - 1 ≠ j by omega,
    show j + 1 ≠ j by omega, show j + 2 ≠ j by omega,
    show j + 3 ≠ j by omega, show j + 4 ≠ j by omega] using h

/-- Tail-recursive iteration of the packed cyclic transition. -/
def cyclicIterate (w : Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => cyclicIterate w t (cyclicStep w x)

/-- A three-step single-site-annihilation witness on the 256-cell ring. -/
def annihilationA : Nat := 0x2e8

/-- The same witness with only bit eight flipped. -/
def annihilationB : Nat := 0x3e8

theorem annihilation_single_bit : annihilationA ^^^ annihilationB = 1 <<< 8 := by decide

/-- The previous four-step disappearance certificate was not minimal: these
rows coalesce after exactly three steps, while differing at their initial bit 8. -/
theorem cyclic_single_flip_annihilates_three :
    cyclicIterate 256 3 annihilationA = cyclicIterate 256 3 annihilationB := by decide

/-- Expand a packed state into the exact cell ordering used by `Spec`. -/
def rowOfNat256 (x : Nat) : List Bool :=
  (List.range ruleWidth).map fun i => x.testBit i

/-- Flip one specified list cell, leaving the list length unchanged. -/
def flipListAt (row : List Bool) (j : Nat) : List Bool :=
  row.set j !(row.getD j false)

/-- The packet's two-cell collision is also a direct theorem about the locked
list update, independently of the packed `cyclicStep` definition. -/
theorem spec_two_site_collision_one_step :
    stepRow (rowOfNat256 22) = stepRow (rowOfNat256 26) := by
  decide

/-- The counterexample applies directly to the locked, cyclic `Spec.iterRow`,
not merely to an independently defined Python or infinite-open-row model. -/
theorem spec_single_flip_annihilates_three :
    iterRow 3 (rowOfNat256 annihilationA) = iterRow 3 (rowOfNat256 annihilationB) := by
  decide

/-- The two explicit rows really are a one-cell perturbation. -/
theorem spec_annihilation_rows_differ_at_one_cell :
    rowOfNat256 annihilationB = flipListAt (rowOfNat256 annihilationA) 8 := by
  decide

end Rule110Damage
