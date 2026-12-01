import Spec

/-!
# Rule 110: local Boolean calculus, damage dynamics, and collisions

This is a standalone research module, not a candidate. It imports only `Spec`.
All definitions are independent of any particular 32-bit seed or test input.
This integrated revision is checked with the pinned Lean 4.33.1 toolchain.
The original, independently supplied packet is retained with its first-run logs.
-/

namespace Rule110FirstPrinciples

/-- Algebraic normal form (XOR is GF(2) addition, AND multiplication). -/
theorem rule110_anf (l c r : Bool) :
    rule110 l c r =
      Bool.xor (Bool.xor (Bool.xor c r) (Bool.and c r))
        (Bool.and l (Bool.and c r)) := by
  cases l <;> cases c <;> cases r <;> decide

/-- Boolean derivative with respect to the LEFT input. -/
theorem derivative_left (c r : Bool) :
    Bool.xor (rule110 false c r) (rule110 true c r) =
      Bool.and c r := by
  cases c <;> cases r <;> decide

/-- Boolean derivative with respect to the CENTRE input. -/
theorem derivative_centre (l r : Bool) :
    Bool.xor (rule110 l false r) (rule110 l true r) =
      Bool.or (!r) l := by
  cases l <;> cases r <;> decide

/-- Boolean derivative with respect to the RIGHT input. -/
theorem derivative_right (l c : Bool) :
    Bool.xor (rule110 l c false) (rule110 l c true) =
      Bool.or (!c) l := by
  cases l <;> cases c <;> decide

/-- The first-order part of the EXACT two-trajectory defect update. -/
def tangent (l c r dl dc dr : Bool) : Bool :=
  Bool.xor
    (Bool.xor (Bool.and (Bool.and c r) dl)
      (Bool.and (Bool.or (!r) l) dc))
    (Bool.and (Bool.or (!c) l) dr)

/-- Simultaneously changed inputs interact: quadratic and cubic corrections. -/
def nonlinear (l c r dl dc dr : Bool) : Bool :=
  Bool.xor
    (Bool.xor
      (Bool.xor
        (Bool.and (!l) (Bool.and dc dr))
        (Bool.and r (Bool.and dl dc)))
      (Bool.and c (Bool.and dl dr)))
    (Bool.and dl (Bool.and dc dr))

/-- Exact finite-difference identity, NOT merely a linearization.
    A second trajectory is `l xor dl`, `c xor dc`, `r xor dr`. -/
theorem damage_identity (l c r dl dc dr : Bool) :
    Bool.xor (rule110 l c r)
      (rule110 (Bool.xor l dl) (Bool.xor c dc) (Bool.xor r dr)) =
        Bool.xor (tangent l c r dl dc dr)
          (nonlinear l c r dl dc dr) := by
  cases l <;> cases c <;> cases r <;>
    cases dl <;> cases dc <;> cases dr <;> decide

/-- The nonlinear correction vanishes for an initially single-coordinate
    perturbation in one neighbourhood. It need not vanish later. -/
theorem nonlinear_single_left (l c r : Bool) : nonlinear l c r true false false = false := by
  cases l <;> cases c <;> cases r <;> decide

theorem nonlinear_single_centre (l c r : Bool) : nonlinear l c r false true false = false := by
  cases l <;> cases c <;> cases r <;> decide

theorem nonlinear_single_right (l c r : Bool) : nonlinear l c r false false true = false := by
  cases l <;> cases c <;> cases r <;> decide

/-- Two adjacent output tests cannot both be insensitive to a flipped
    intermediate cell. This implies a one-site defect survives one step. -/
theorem local_one_flip_survives (a b c d : Bool) :
    (rule110 a b c ≠ rule110 a b (!c)) ∨
      (rule110 b c d ≠ rule110 b (!c) d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Finite cyclic packed Rule 110, for arbitrary positive width; the
    256-bit specialisation is the exact mathematical transition of the spec. -/
def cyclicStep (w x : Nat) : Nat :=
  let mask := (1 <<< w) - 1
  let right := (x >>> 1) ||| ((x &&& 1) <<< (w - 1))
  let left := (x <<< 1) ||| (x >>> (w - 1))
  ((x ||| right) ^^^ (left &&& x &&& right)) &&& mask

/-- TWO adjacent flipped input cells can cancel completely in one update. -/
theorem two_site_collision_a : cyclicStep 256 22 = 31 := by decide
theorem two_site_collision_b : cyclicStep 256 26 = 31 := by decide

/-- Global non-injectivity, with an explicit two-cell-difference witness. -/
theorem cyclic256_not_injective : ¬ Function.Injective (cyclicStep 256) := by
  intro h
  have hc : (22 : Nat) = 26 := h (two_site_collision_a.trans two_site_collision_b.symm)
  omega

/-- Both spatially uniform configurations collapse to the all-zero row. -/
theorem uniform_zero_fixed : cyclicStep 256 0 = 0 := by decide
theorem uniform_one_erased : cyclicStep 256 ((1 <<< 256) - 1) = 0 := by decide

/-- Local nonlinearity: the rule is NOT additive over bitwise XOR. -/
theorem local_not_linear :
    rule110 false true true ≠
      Bool.xor (rule110 false true false) (rule110 false false true) := by decide

/-- Infinite-lattice version of the same exact local rule. -/
abbrev InfiniteRow := Int → Bool

def stepInfinite (x : InfiniteRow) : InfiniteRow := fun i =>
  rule110 (x (i - 1)) (x i) (x (i + 1))

def flipAt (x : InfiniteRow) (j : Int) : InfiniteRow := fun i =>
  if i = j then !(x i) else x i

/-- A one-cell flip always leaves a detectable difference after one update;
    one of the outputs at positions j-1 or j must change. -/
theorem one_flip_persists_global (x : InfiniteRow) (j : Int) :
    stepInfinite x (j - 1) ≠ stepInfinite (flipAt x j) (j - 1) ∨
    stepInfinite x j ≠ stepInfinite (flipAt x j) j := by
  have ha : stepInfinite x (j - 1) =
      rule110 (x (j - 2)) (x (j - 1)) (x j) := by
    simp [stepInfinite, show (j - 1) - 1 = j - 2 by omega,
          show (j - 1) + 1 = j by omega]
  have hb : stepInfinite (flipAt x j) (j - 1) =
      rule110 (x (j - 2)) (x (j - 1)) (!(x j)) := by
    simp [stepInfinite, flipAt,
          show (j - 1) - 1 = j - 2 by omega,
          show (j - 1) + 1 = j by omega,
          show j - 2 ≠ j by omega,
          show j - 1 ≠ j by omega]
  have hc : stepInfinite x j =
      rule110 (x (j - 1)) (x j) (x (j + 1)) := rfl
  have hd : stepInfinite (flipAt x j) j =
      rule110 (x (j - 1)) (!(x j)) (x (j + 1)) := by
    simp [stepInfinite, flipAt, show j - 1 ≠ j by omega,
          show j + 1 ≠ j by omega]
  rcases local_one_flip_survives (x (j - 2)) (x (j - 1)) (x j) (x (j + 1)) with h | h
  · left
    rw [ha, hb]
    exact h
  · right
    rw [hc, hd]
    exact h

/-- Irreversibility is compatible with local one-bit persistence:
    the two distinct spatially uniform infinite configurations collapse. -/
theorem infinite_not_injective : ¬ Function.Injective stepInfinite := by
  intro hinj
  have h : stepInfinite (fun _ : Int => false) =
           stepInfinite (fun _ : Int => true) := by
    funext i
    rfl
  have hxy : (false : Bool) = true := congrFun (hinj h) (0 : Int)
  cases hxy

end Rule110FirstPrinciples
