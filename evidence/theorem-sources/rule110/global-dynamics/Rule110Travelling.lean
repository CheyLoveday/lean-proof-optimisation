import Rule110SpecCausal

/-! A periodic travelling defect and exactly transportable finite patches. -/
namespace Rule110GlobalDynamics

open Rule110Causal Rule110SpecCausal

/-- Period-four background `...11101110...` with `phase 0 = true`. -/
def phase (i : Int) : Bool := decide (i % 4 ≠ 3)

/-- Right translation by an integer amount. -/
def shift (s : Int) (x : Row) : Row := fun i => x (i - s)

/-- Translation adds. -/
theorem shift_add (a b : Int) (x : Row) :
    shift (a + b) x = shift a (shift b x) := by
  funext i
  simp [shift, show i - (a + b) = (i - a) - b by omega]

/-- Translation commutes with one Rule 110 update. -/
theorem shift_step (s : Int) (x : Row) : step (shift s x) = shift s (step x) := by
  funext i
  simp [step, shift, show (i - 1) - s = (i - s) - 1 by omega,
    show (i + 1) - s = (i - s) + 1 by omega]

/-- Translation commutes with arbitrary Rule 110 iteration. -/
theorem shift_evolve (s : Int) (t : Nat) (x : Row) :
    evolve t (shift s x) = shift s (evolve t x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [evolve, ih, shift_step]

/-- The periodic background moves two sites right on every update. -/
theorem phase_step : step phase = shift 2 phase := by
  funext i
  have h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases h with h | h | h | h
  all_goals
    simp [step, phase, shift,
      show (i - 1) % 4 = (i % 4 - 1) % 4 by omega,
      show (i + 1) % 4 = (i % 4 + 1) % 4 by omega,
      show (i - 2) % 4 = (i % 4 - 2) % 4 by omega, h]
  all_goals decide

/-- Two updates restore the periodic background. -/
theorem phase_two : evolve 2 phase = phase := by
  change step (step phase) = phase
  calc
    step (step phase) = step (shift 2 phase) := by rw [phase_step]
    _ = shift 2 (step phase) := by rw [shift_step]
    _ = shift 2 (shift 2 phase) := by rw [phase_step]
    _ = phase := by
      funext i
      simp [phase, shift, show ((i - 2) - 2) % 4 = i % 4 by omega]

/-- Three updates also move the background two sites right. -/
theorem phase_three : evolve 3 phase = shift 2 phase := by
  change step (evolve 2 phase) = shift 2 phase
  rw [phase_two]
  exact phase_step

/-- Explicit two-step defect shape on that background. -/
def wave : Row := fun i =>
  Bool.xor (phase i) (decide (i = -1 ∨ i = 1 ∨ i = 2))

/-- The site-zero perturbation reaches exactly `wave` after two updates. -/
theorem wave_two : evolve 2 (Rule110FirstPrinciples.flipAt phase 0) = wave := by
  funext i
  by_cases hi : i < -2 ∨ i > 2
  · have hwave : wave i = phase i := by
      simp [wave, show i ≠ -1 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
    calc
      evolve 2 (Rule110FirstPrinciples.flipAt phase 0) i = evolve 2 phase i := by
        apply evolve_local 2
        intro j hj1 hj2
        have hbound : leftBound 2 = 2 := by decide
        simp only [hbound] at *
        unfold Rule110FirstPrinciples.flipAt
        split
        next hzero => subst j; omega
        next => rfl
      _ = phase i := congrFun phase_two i
      _ = wave i := hwave.symm
  · have h : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide

/-- Three applications from `wave` are exactly a two-site translation. -/
theorem wave_three : evolve 3 wave = shift 2 wave := by
  funext i
  by_cases hi : i < -4 ∨ i > 5
  · have hshift : shift 2 wave i = shift 2 phase i := by
      simp [shift, wave, show i - 2 ≠ -1 by omega,
        show i - 2 ≠ 1 by omega, show i - 2 ≠ 2 by omega]
    calc
      evolve 3 wave i = evolve 3 phase i := by
        apply evolve_local 3
        intro j hj1 hj2
        have hbound : leftBound 3 = 2 := by decide
        simp only [hbound] at *
        simp [wave, show j ≠ -1 by omega,
          show j ≠ 1 by omega, show j ≠ 2 by omega]
      _ = shift 2 phase i := congrFun phase_three i
      _ = shift 2 wave i := hshift.symm
  · have h : i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨
      i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide

/-- The one-bit row at the origin. -/
def singleOne : Row := fun i => decide (i = 0)

theorem evolve_zero_row_fn (t : Nat) :
    evolve t (fun _ : Int => false) = (fun _ : Int => false) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change step (evolve t (fun _ : Int => false)) = (fun _ : Int => false)
      rw [ih]
      apply funext
      intro i
      rfl

@[simp] theorem evolve_zero_row (t : Nat) (i : Int) :
    evolve t (fun _ : Int => false) i = false :=
  congrFun (evolve_zero_row_fn t) i

/-- No influence reaches the left of the usual radius-one cone. -/
theorem singleOne_far_left (t : Nat) (i : Int) (hi : i < -(t : Int)) :
    evolve t singleOne i = false := by
  induction t generalizing i with
  | zero => simp [evolve, singleOne, show i ≠ 0 by omega]
  | succ t ih =>
      change rule110 (evolve t singleOne (i - 1)) (evolve t singleOne i)
        (evolve t singleOne (i + 1)) = false
      rw [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
      decide

/-- Its leftmost one moves exactly one site left per generation. -/
theorem singleOne_boundary (t : Nat) : evolve t singleOne (-(t : Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change rule110 (evolve t singleOne (-(t + 1 : Nat) - 1))
        (evolve t singleOne (-(t + 1 : Nat)))
        (evolve t singleOne (-(t + 1 : Nat) + 1)) = true
      rw [singleOne_far_left t _ (by omega),
        singleOne_far_left t _ (by omega),
        show -(t + 1 : Nat) + 1 = -(t : Int) by omega, ih]
      decide

end Rule110GlobalDynamics
