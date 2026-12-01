import Rule110LocalCalculus

/-!
# Rule 110: 3-step directional causal cone and compositional locality

The local 3-step map is explicitly defined by the seven-neighbourhood formula.
The small case theorem proves it ignores its extreme-left input.
`LocalRadius` and `compose_radius` are generic facts about causal operators.

**Adapter still required:** prove that `macro3` is definitionally/extensionally
identical to three iterations of the locked Rule 110 `stepRow` on periodic
lattices. Until that is checked, do not mark this file as a completed
end-to-end theorem for `caSpecN` or use it to certify a submission.

Lean 4.33.1 compilation is not yet available in this environment.
-/

namespace Rule110Causal

/-- Seven-site scalar light-cone representation of three Rule 110 steps. -/
def threeStepCenter (a b c d e f g : Bool) : Bool :=
  let y1 := rule110 a b c
  let y2 := rule110 b c d
  let y3 := rule110 c d e
  let y4 := rule110 d e f
  let y5 := rule110 e f g
  let z2 := rule110 y1 y2 y3
  let z3 := rule110 y2 y3 y4
  let z4 := rule110 y3 y4 y5
  rule110 z2 z3 z4

/-- Even though the formal radius-three light cone includes `a`, its value
    is independent of that input for every Boolean assignment. -/
theorem threeStep_forgets_extreme_left (a b c d e f g : Bool) :
    threeStepCenter a b c d e f g =
      threeStepCenter false b c d e f g := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> decide

/-- Every candidate for three consecutive maximal-rightward influence gates
    fails. This is the mechanistic local obstruction to a radius-three left input. -/
theorem no_three_saturated_left_gates (b c d e f : Bool) :
    !(b && c && (rule110 b c d) && (rule110 c d e) &&
      rule110 (rule110 b c d) (rule110 c d e) (rule110 d e f)) = true := by
  cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

abbrev Row := Int → Bool

/-- `step` is the infinite-lattice version; the official `Spec.stepRow` is
    the 256-periodic finite-ring instance. -/
def step (x : Row) : Row := fun i =>
  rule110 (x (i - 1)) (x i) (x (i + 1))

/-- Actual Rule 110 iteration on the infinite lattice. -/
def evolve : Nat → Row → Row
  | 0, x => x
  | t + 1, x => step (evolve t x)

/-- The improved left radius, written without a rational-ceiling dependency. -/
def leftBound (t : Nat) : Nat := 2 * (t / 3) + t % 3

/-- `leftBound t` is the integer ceiling of `2*t/3`, characterized using
only Nat inequalities. -/
theorem leftBound_is_ceil (t : Nat) :
    2 * t ≤ 3 * leftBound t ∧ 3 * leftBound t < 2 * t + 3 := by
  have ht := Nat.div_add_mod t 3
  have hr := Nat.mod_lt t (by decide : 0 < 3)
  dsimp [leftBound]
  omega

/-- The macro-step uses only an explicit seven-cell input window. -/
def macro3 (x : Row) : Row := fun i =>
  threeStepCenter
    (x (i - 3)) (x (i - 2)) (x (i - 1)) (x i)
    (x (i + 1)) (x (i + 2)) (x (i + 3))

/-- Operator `T` has an asymmetric causal window [i-left, i+right]. -/
def LocalRadius (T : Row → Row) (left right : Nat) : Prop :=
  ∀ (x y : Row) (i : Int),
    (∀ (j : Int), i - (left : Int) ≤ j →
      j ≤ i + (right : Int) → x j = y j) → T x i = T y i

/-- Causal windows add under composition. This applies far beyond Rule 110. -/
theorem compose_radius {A B : Row → Row} {la ra lb rb : Nat}
    (hA : LocalRadius A la ra) (hB : LocalRadius B lb rb) :
    LocalRadius (fun x => A (B x)) (la + lb) (ra + rb) := by
  intro x y i h
  apply hA (B x) (B y) i
  intro j hj1 hj2
  apply hB x y j
  intro k hk1 hk2
  exact h k (by omega) (by omega)

/-- Radius-one light cone of the original Rule 110 local update. -/
theorem step_local : LocalRadius step 1 1 := by
  intro x y i h
  change rule110 (x (i - 1)) (x i) (x (i + 1)) =
    rule110 (y (i - 1)) (y i) (y (i + 1))
  rw [h (i - 1) (by omega) (by omega),
      h i (by omega) (by omega),
      h (i + 1) (by omega) (by omega)]

/-- The three-step macro is already a (2,3), not (3,3), local operator. -/
theorem macro3_local : LocalRadius macro3 2 3 := by
  intro x y i h
  change threeStepCenter
    (x (i - 3)) (x (i - 2)) (x (i - 1)) (x i)
    (x (i + 1)) (x (i + 2)) (x (i + 3)) =
    threeStepCenter
    (y (i - 3)) (y (i - 2)) (y (i - 1)) (y i)
    (y (i + 1)) (y (i + 2)) (y (i + 3))
  rw [threeStep_forgets_extreme_left (x (i - 3)),
      threeStep_forgets_extreme_left (y (i - 3))]
  rw [h (i - 2) (by omega) (by omega),
      h (i - 1) (by omega) (by omega),
      h i (by omega) (by omega),
      h (i + 1) (by omega) (by omega),
      h (i + 2) (by omega) (by omega),
      h (i + 3) (by omega) (by omega)]

/-- The explicit seven-cell macro is exactly three actual Rule 110 updates.
This closes the adapter left open in the submitted research packet. -/
theorem macro3_eq_three_steps (x : Row) :
    macro3 x = step (step (step x)) := by
  funext i
  simp [macro3, step, threeStepCenter,
    show i - 1 - 1 = i - 2 by omega, show i - 2 - 1 = i - 3 by omega,
    show i - 2 + 1 = i - 1 by omega, show i + 1 + 1 = i + 2 by omega,
    show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega]

/-- Evolution times add by composition. -/
theorem evolve_add (m n : Nat) (x : Row) :
    evolve (m + n) x = evolve n (evolve m x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evolve, ih]

/-- The generic radius-one cone, retained as a control for the sharper bound. -/
theorem evolve_naive_local (t : Nat) : LocalRadius (evolve t) t t := by
  induction t with
  | zero =>
      intro x y i h
      exact h i (by omega) (by omega)
  | succ t ih =>
      have hc := compose_radius step_local ih
      simpa only [evolve, Nat.succ_eq_add_one, Nat.add_comm] using hc

/-- Iterate the compiled three-step scalar macro. -/
def iterate3 : Nat → Row → Row
  | 0, x => x
  | q + 1, x => macro3 (iterate3 q x)

/-- Every three generations add only two cells to the left causal radius and
    three to the right. This becomes the actual Rule 110 causal cone once the
    `macro3 = step ∘ step ∘ step` adapter is checked. -/
theorem iterate3_local (q : Nat) : LocalRadius (iterate3 q) (2*q) (3*q) := by
  induction q with
  | zero =>
      intro x y i h
      exact h i (by omega) (by omega)
  | succ q ih =>
      have hc := compose_radius macro3_local ih
      simpa only [iterate3, Nat.mul_succ, Nat.add_comm] using hc

/-- Three-step blocks are literally blocks of the actual Rule 110 iterator. -/
theorem iterate3_eq_evolve (q : Nat) (x : Row) :
    iterate3 q x = evolve (3 * q) x := by
  induction q with
  | zero => rfl
  | succ q ih =>
      change macro3 (iterate3 q x) = evolve (3 * (q + 1)) x
      rw [ih, macro3_eq_three_steps]
      simp [evolve, Nat.mul_succ]

/-- A block-and-remainder decomposition with the improved three-step bound. -/
theorem evolve_block_local (q r : Nat) :
    LocalRadius (evolve (3 * q + r)) (2 * q + r) (3 * q + r) := by
  have hc := compose_radius (evolve_naive_local r) (iterate3_local q)
  have heq : (fun x => evolve r (iterate3 q x)) = evolve (3 * q + r) := by
    funext x
    rw [iterate3_eq_evolve, ← evolve_add]
  rw [heq] at hc
  simpa only [Nat.add_comm] using hc

/-- Universal asymmetric causal cone for actual Rule 110 evolution.  If two
initial rows agree on `[i-leftBound t, i+t]`, their time-`t` outputs at `i`
agree. -/
theorem evolve_local (t : Nat) : LocalRadius (evolve t) (leftBound t) t := by
  change LocalRadius (evolve t) (2 * (t / 3) + t % 3) t
  have h := evolve_block_local (t / 3) (t % 3)
  have ht : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
  rwa [ht] at h

/-- A single initial defect outside a site's backward causal cone cannot
change that output. -/
theorem evolve_eq_of_single_flip_outside (x : Row) (j : Int) (t : Nat) (i : Int)
    (h : i < j - (t : Int) ∨ j + (leftBound t : Int) < i) :
    evolve t x i = evolve t (Rule110FirstPrinciples.flipAt x j) i := by
  apply evolve_local t
  intro k hk1 hk2
  unfold Rule110FirstPrinciples.flipAt
  split
  next heq =>
    subst k
    omega
  next => rfl

/-- Contrapositive form: every observed single-defect influence lies in the
asymmetric forward cone `[j-t, j+leftBound t]`. -/
theorem single_flip_influence_bounds (x : Row) (j : Int) (t : Nat) (i : Int)
    (hne : evolve t x i ≠ evolve t (Rule110FirstPrinciples.flipAt x j) i) :
    j - (t : Int) ≤ i ∧ i ≤ j + (leftBound t : Int) := by
  by_cases hlo : j - (t : Int) ≤ i
  · by_cases hhi : i ≤ j + (leftBound t : Int)
    · exact ⟨hlo, hhi⟩
    · have hout : i < j - (t : Int) ∨ j + (leftBound t : Int) < i := Or.inr (by omega)
      exact absurd (evolve_eq_of_single_flip_outside x j t i hout) hne
  · have hout : i < j - (t : Int) ∨ j + (leftBound t : Int) < i := Or.inl (by omega)
    exact absurd (evolve_eq_of_single_flip_outside x j t i hout) hne

end Rule110Causal
