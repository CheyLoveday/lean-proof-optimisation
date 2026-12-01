import Rule110PeriodObstruction

/-! The exact preperiod and period of the 256-ring travelling defect. -/

namespace Rule110GlobalDynamics

open Rule110Causal Rule110SpecCausal

/-- The initial pulse on one 256-cell ring, before periodic extension. -/
def ringInitialValue (i : Int) : Bool := if i = 0 then !(phase i) else phase i

/-- The 256-periodic initial row, with a flip at every multiple of 256. -/
def ringInitial : Row := fun i => ringInitialValue (i % 256)

@[simp] theorem ringInitial_apply (i : Int) : ringInitial i = ringInitialValue (i % 256) := rfl

/-- On a window with a fixed quotient, the periodic pulse is one translated one-bit flip. -/
theorem ringInitial_as_shift (j q : Int) (hq : j / 256 = q) :
    ringInitial j = shift (256 * q) (Rule110FirstPrinciples.flipAt phase 0) j := by
  change ringInitialValue (j % 256) =
    (if j - 256 * q = 0 then !(phase (j - 256 * q)) else phase (j - 256 * q))
  rw [show j - 256 * q = j % 256 by omega]
  rfl

/-- Two steps give the wave away from the boundary of the period. -/
theorem ring_initial_two_interior (i : Int) (hi : 3 ≤ i % 256 ∧ i % 256 ≤ 252) :
    evolve 2 ringInitial i = ringWave i := by
  let q := i / 256
  have hlocal : evolve 2 ringInitial i =
      evolve 2 (shift (256 * q) (Rule110FirstPrinciples.flipAt phase 0)) i := by
    apply evolve_local 2
    intro j hj1 hj2
    have hb : leftBound 2 = 2 := by decide
    simp only [hb] at *
    exact ringInitial_as_shift j q (by dsimp [q]; omega)
  calc
    evolve 2 ringInitial i =
        evolve 2 (shift (256 * q) (Rule110FirstPrinciples.flipAt phase 0)) i := hlocal
    _ = shift (256 * q) (evolve 2 (Rule110FirstPrinciples.flipAt phase 0)) i :=
      congrFun (shift_evolve _ _ _) i
    _ = shift (256 * q) wave i := by rw [wave_two]
    _ = ringWave i := ringWave_as_shift i (by omega)

/-- The six remaining residues follow by direct evaluation of the two-step neighbourhood. -/
theorem ring_initial_two_boundary (i : Int)
    (hi : i % 256 = 0 ∨ i % 256 = 1 ∨ i % 256 = 2 ∨
      i % 256 = 253 ∨ i % 256 = 254 ∨ i % 256 = 255) :
    evolve 2 ringInitial i = ringWave i := by
  rcases hi with h | h | h | h | h | h
  all_goals
    have hm2 : ringInitial (i - 2) = ringInitialValue ((i % 256 - 2) % 256) := by
      change ringInitialValue ((i - 2) % 256) = ringInitialValue ((i % 256 - 2) % 256)
      congr 1
      omega
    have hm1 : ringInitial (i - 1) = ringInitialValue ((i % 256 - 1) % 256) := by
      change ringInitialValue ((i - 1) % 256) = ringInitialValue ((i % 256 - 1) % 256)
      congr 1
      omega
    have hp1 : ringInitial (i + 1) = ringInitialValue ((i % 256 + 1) % 256) := by
      change ringInitialValue ((i + 1) % 256) = ringInitialValue ((i % 256 + 1) % 256)
      congr 1
      omega
    have hp2 : ringInitial (i + 2) = ringInitialValue ((i % 256 + 2) % 256) := by
      change ringInitialValue ((i + 2) % 256) = ringInitialValue ((i % 256 + 2) % 256)
      congr 1
      omega
    change step (step ringInitial) i = ringWave i
    simp only [step, show i - 1 - 1 = i - 2 by omega,
      show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega,
      show i + 1 + 1 = i + 2 by omega, hm2, hm1, hp1, hp2,
      ringInitial_apply, ringWave_apply, h]
  all_goals decide

/-- Two actual updates of the periodic pulse produce the recurrent wave. -/
theorem ring_initial_two : evolve 2 ringInitial = ringWave := by
  funext i
  by_cases hi : 3 ≤ i % 256 ∧ i % 256 ≤ 252
  · exact ring_initial_two_interior i hi
  · apply ring_initial_two_boundary i
    omega

/-- Pointwise recurrence packaged at the row level. -/
theorem ring_wave_three_row : evolve 3 ringWave = shift 2 ringWave :=
  funext ring_wave_three

/-- Exactly `q` three-step blocks translate the ring wave by `2*q` sites. -/
theorem ring_wave_blocks (q : Nat) :
    evolve (3 * q) ringWave = shift (2 * (q : Int)) ringWave :=
  evolve_three_mul_of_fixed ring_wave_three_row q

/-- All three residue classes of time have an explicit shifted-shape formula. -/
theorem ring_wave_at_mod_three (q r : Nat) :
    evolve (3 * q + r) ringWave = shift (2 * (q : Int)) (evolve r ringWave) := by
  calc
    evolve (3 * q + r) ringWave = evolve r (evolve (3 * q) ringWave) :=
      evolve_add (3 * q) r ringWave
    _ = evolve r (shift (2 * (q : Int)) ringWave) := by rw [ring_wave_blocks]
    _ = shift (2 * (q : Int)) (evolve r ringWave) := shift_evolve _ _ _

/-- After entering the wave, every subsequent initial-row state is given by the wave. -/
theorem ring_initial_tail (t : Nat) : evolve (t + 2) ringInitial = evolve t ringWave := by
  rw [show t + 2 = 2 + t by omega, evolve_add, ring_initial_two]

/-- The 256-period gives spatial translation by 256. -/
theorem shift_256_ringWave : shift 256 ringWave = ringWave := by
  funext i
  change ringWave (i - 256) = ringWave i
  calc
    ringWave (i - 256) = ringWave ((i - 256) + 256) := (ringWave_periodic (i - 256)).symm
    _ = ringWave i := by congr 2; omega

/-- One complete spatial traversal takes 384 updates of the recurrent wave. -/
theorem ring_wave_384 : evolve 384 ringWave = ringWave := by
  have h := ring_wave_blocks 128
  rw [show 3 * 128 = 384 by decide,
    show 2 * ((128 : Nat) : Int) = 256 by decide, shift_256_ringWave] at h
  exact h

/-- Reading modulo 256 does not change the period-four background. -/
theorem phase_mod_256 (i : Int) : phase (i % 256) = phase i := by
  unfold phase
  rw [show (i % 256) % 4 = i % 4 by omega]

/-- The ring wave is the phase with exactly residues 1, 2 and 255 toggled. -/
theorem ringWave_eq_phase_xor (i : Int) :
    ringWave i = Bool.xor (phase i)
      (decide (i % 256 = 1 ∨ i % 256 = 2 ∨ i % 256 = 255)) := by
  have hn : 0 ≤ i % 256 := Int.emod_nonneg _ (by decide)
  simp only [ringWave_apply, ringValue, wave, phase_mod_256]
  by_cases h1 : i % 256 = 1 <;>
    by_cases h2 : i % 256 = 2 <;>
    by_cases h255 : i % 256 = 255 <;>
    simp [h1, h2, h255, show i % 256 ≠ -1 by omega]

/-- Away from those three residues, a ring-wave value is just its phase. -/
theorem ringWave_eq_phase (i : Int)
    (h1 : i % 256 ≠ 1) (h2 : i % 256 ≠ 2) (h255 : i % 256 ≠ 255) :
    ringWave i = phase i := by
  rw [ringWave_eq_phase_xor]
  simp [h1, h2, h255]

/-- Read a translated-row equality at a target point. -/
theorem eq_at_of_shift_eq {x y : Row} {s : Int} (h : shift s x = y) (i : Int) :
    x i = y (i + s) := by
  have hi := congrFun h (i + s)
  change x ((i + s) - s) = y (i + s) at hi
  rwa [show (i + s) - s = i by omega] at hi

/-- No return in a three-step block with at least three and fewer than 128 blocks. -/
theorem ringWave_no_return_large {q r : Nat}
    (hlo : 3 ≤ q) (hhi : q < 128) (hr : r < 3) :
    evolve (3 * q + r) ringWave ≠ ringWave := by
  intro heq
  rw [ring_wave_at_mod_three] at heq
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hqpar : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hr' with rfl | rfl | rfl
  · by_cases hq127 : q = 127
    · subst q
      have hc := eq_at_of_shift_eq heq 1
      have hbad : ringWave 1 ≠ ringWave (1 + 2 * (127 : Int)) := by decide
      exact hbad hc
    · rcases hqpar with hq | hq
      · have hc := eq_at_of_shift_eq heq 1
        change ringWave 1 = ringWave (1 + 2 * (q : Int)) at hc
        have ht : ringWave (1 + 2 * (q : Int)) = true := by
          rw [ringWave_eq_phase _ (by omega) (by omega) (by omega)]
          simp [phase]
          omega
        have hs : ringWave 1 = false := by decide
        rw [hs, ht] at hc
        simp at hc
      · have hc := eq_at_of_shift_eq heq 3
        change ringWave 3 = ringWave (3 + 2 * (q : Int)) at hc
        have ht : ringWave (3 + 2 * (q : Int)) = true := by
          rw [ringWave_eq_phase _ (by omega) (by omega) (by omega)]
          simp [phase]
          omega
        have hs : ringWave 3 = false := by decide
        rw [hs, ht] at hc
        simp at hc
  · rcases hqpar with hq | hq
    · have hc := eq_at_of_shift_eq heq 1
      have ht : ringWave (1 + 2 * (q : Int)) = true := by
        rw [ringWave_eq_phase _ (by omega) (by omega) (by omega)]
        simp [phase]
        omega
      have hs : evolve 1 ringWave 1 = false := by decide
      rw [hs, ht] at hc
      simp at hc
    · have hc := eq_at_of_shift_eq heq 2
      have ht : ringWave (2 + 2 * (q : Int)) = true := by
        rw [ringWave_eq_phase _ (by omega) (by omega) (by omega)]
        simp [phase]
        omega
      have hs : evolve 1 ringWave 2 = false := by decide
      rw [hs, ht] at hc
      simp at hc
  · rcases hqpar with hq | hq
    · have hc := eq_at_of_shift_eq heq 1
      have ht : ringWave (1 + 2 * (q : Int)) = true := by
        rw [ringWave_eq_phase _ (by omega) (by omega) (by omega)]
        simp [phase]
        omega
      have hs : evolve 2 ringWave 1 = false := by decide
      rw [hs, ht] at hc
      simp at hc
    · by_cases hq125 : q = 125
      · subst q
        have hc := eq_at_of_shift_eq heq 8
        have hbad : evolve 2 ringWave 8 ≠ ringWave (8 + 2 * (125 : Int)) := by decide
        exact hbad hc
      · have hc := eq_at_of_shift_eq heq 5
        have ht : ringWave (5 + 2 * (q : Int)) = false := by
          rw [ringWave_eq_phase _ (by omega) (by omega) (by omega)]
          apply (phase_eq_false_iff _).2
          omega
        have hs : evolve 2 ringWave 5 = true := by decide
        rw [hs, ht] at hc
        simp at hc

/-- The eight small positive trajectories are distinguished by exact cell evaluations. -/
theorem ringWave_no_return_small {q r : Nat}
    (hq : q ≤ 2) (hr : r < 3) (ht : 0 < 3 * q + r) :
    evolve (3 * q + r) ringWave ≠ ringWave := by
  intro heq
  have hcases :
      (q = 0 ∧ r = 1) ∨ (q = 0 ∧ r = 2) ∨
      (q = 1 ∧ r = 0) ∨ (q = 1 ∧ r = 1) ∨ (q = 1 ∧ r = 2) ∨
      (q = 2 ∧ r = 0) ∨ (q = 2 ∧ r = 1) ∨ (q = 2 ∧ r = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hbad : evolve 1 ringWave 3 ≠ ringWave 3 := by decide
    exact hbad (congrFun heq 3)
  · have hbad : evolve 2 ringWave 2 ≠ ringWave 2 := by decide
    exact hbad (congrFun heq 2)
  · have hbad : evolve 3 ringWave 1 ≠ ringWave 1 := by decide
    exact hbad (congrFun heq 1)
  · have hbad : evolve 4 ringWave 0 ≠ ringWave 0 := by decide
    exact hbad (congrFun heq 0)
  · have hbad : evolve 5 ringWave 0 ≠ ringWave 0 := by decide
    exact hbad (congrFun heq 0)
  · have hbad : evolve 6 ringWave 3 ≠ ringWave 3 := by decide
    exact hbad (congrFun heq 3)
  · have hbad : evolve 7 ringWave 5 ≠ ringWave 5 := by decide
    exact hbad (congrFun heq 5)
  · have hbad : evolve 8 ringWave 3 ≠ ringWave 3 := by decide
    exact hbad (congrFun heq 3)

/-- No positive time shorter than 384 returns the recurrent wave to itself. -/
theorem ring_wave_no_short_return {t : Nat} (ht : 0 < t) (hshort : t < 384) :
    evolve t ringWave ≠ ringWave := by
  have htr : t = 3 * (t / 3) + t % 3 := by omega
  rw [htr]
  by_cases hq : t / 3 ≤ 2
  · exact ringWave_no_return_small hq (Nat.mod_lt _ (by decide)) (by omega)
  · exact ringWave_no_return_large (by omega) (by omega) (Nat.mod_lt _ (by decide))

/-- Exact preperiod and minimum positive period of an infinite-row trajectory. -/
def ExactCycle (x : Row) (preperiod period : Nat) : Prop :=
  evolve (preperiod + period) x = evolve preperiod x ∧
    (∀ k : Nat, k < preperiod → evolve (k + period) x ≠ evolve k x) ∧
    ∀ t : Nat, 0 < t → t < period → evolve (preperiod + t) x ≠ evolve preperiod x

/-- The initial pulse returns to the wave after 386 total updates. -/
theorem ring_initial_386 : evolve 386 ringInitial = ringWave := by
  have h := ring_initial_tail 384
  rw [show 384 + 2 = 386 by decide, ring_wave_384] at h
  exact h

/-- The recurrent trajectory has exact preperiod two and minimal period 384. -/
theorem ringInitial_exact_cycle : ExactCycle ringInitial 2 384 := by
  refine ⟨?_, ?_, ?_⟩
  · change evolve 386 ringInitial = evolve 2 ringInitial
    rw [ring_initial_two]
    exact ring_initial_386
  · intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · intro heq
      have hstate : evolve 384 ringInitial = shift 254 (evolve 1 ringWave) := by
        rw [show 384 = 382 + 2 by decide, ring_initial_tail,
          show 382 = 3 * 127 + 1 by decide, ring_wave_at_mod_three,
          show 2 * ((127 : Nat) : Int) = 254 by decide]
      rw [show 0 + 384 = 384 by decide] at heq
      rw [hstate] at heq
      have hbad : shift 254 (evolve 1 ringWave) 252 ≠ ringInitial 252 := by decide
      exact hbad (congrFun heq 252)
    · intro heq
      have hstate : evolve 385 ringInitial = shift 254 (evolve 2 ringWave) := by
        rw [show 385 = 383 + 2 by decide, ring_initial_tail,
          show 383 = 3 * 127 + 2 by decide, ring_wave_at_mod_three,
          show 2 * ((127 : Nat) : Int) = 254 by decide]
      rw [show 1 + 384 = 385 by decide] at heq
      rw [hstate] at heq
      have hbad : shift 254 (evolve 2 ringWave) 252 ≠ evolve 1 ringInitial 252 := by decide
      exact hbad (congrFun heq 252)
  · intro t ht hshort
    rw [Nat.add_comm 2 t, ring_initial_tail, ring_initial_two]
    exact ring_wave_no_short_return ht hshort

/-- The actual 256 cells of the initial ring pulse. -/
def ringInitialRow : List Bool := List.ofFn fun i : Fin 256 => ringInitial (i : Int)

@[simp] theorem ringInitialRow_length : ringInitialRow.length = 256 := by
  simp only [ringInitialRow, List.length_ofFn]

/-- The infinite periodic initial pulse is exactly the official finite row's lift. -/
theorem lift256_ringInitialRow : lift256 ringInitialRow = ringInitial := by
  funext i
  have hi : (i % 256).toNat < 256 := by omega
  change (List.ofFn (fun j : Fin 256 => ringInitial (j : Int))).getD
    (i % 256).toNat false = ringInitialValue (i % 256)
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hi]
  change ringInitial ((i % 256).toNat : Int) = ringInitialValue (i % 256)
  rw [show ((i % 256).toNat : Int) = i % 256 by omega, ringInitial_apply,
    show i % 256 % 256 = i % 256 by omega]

/-- Length is preserved by all iterations of the official finite ring. -/
theorem iterRow_length_256 (t : Nat) (row : List Bool) (hlen : row.length = 256) :
    (iterRow t row).length = 256 := by
  induction t generalizing row with
  | zero => exact hlen
  | succ t ih =>
      rw [show iterRow (t + 1) row = iterRow t (stepRow row) by rfl]
      exact ih (stepRow row) (by rw [length_stepRow, hlen])

/-- Equal length-256 rows are determined by their periodic lifts. -/
theorem eq_of_lift256_eq {rowA rowB : List Bool}
    (hlenA : rowA.length = 256) (hlenB : rowB.length = 256)
    (heq : lift256 rowA = lift256 rowB) : rowA = rowB := by
  apply List.ext_getElem (hlenA.trans hlenB.symm)
  intro i hiA hiB
  have hc := congrFun heq (i : Int)
  simp only [lift256] at hc
  rw [show (i : Int) % 256 = i by omega] at hc
  simpa [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB] using hc

/-- Exact preperiod and minimum period under the official finite-ring iteration. -/
def ExactRingCycle (row : List Bool) (preperiod period : Nat) : Prop :=
  iterRow (preperiod + period) row = iterRow preperiod row ∧
    (∀ k : Nat, k < preperiod → iterRow (k + period) row ≠ iterRow k row) ∧
    ∀ t : Nat, 0 < t → t < period →
      iterRow (preperiod + t) row ≠ iterRow preperiod row

/-- An exact lifted cycle gives the same exact cycle for the official finite row. -/
theorem exactRingCycle_of_exactCycle {row : List Bool} {x : Row}
    {preperiod period : Nat} (hlen : row.length = 256)
    (hlift : lift256 row = x) (hx : ExactCycle x preperiod period) :
    ExactRingCycle row preperiod period := by
  refine ⟨?_, ?_, ?_⟩
  · apply eq_of_lift256_eq (iterRow_length_256 _ _ hlen) (iterRow_length_256 _ _ hlen)
    rw [lift256_iterRow, lift256_iterRow, hlift]
    exact hx.1
    exact hlen
    exact hlen
  · intro k hk heq
    apply hx.2.1 k hk
    rw [← hlift, ← lift256_iterRow _ _ hlen, ← lift256_iterRow _ _ hlen, heq]
  · intro t ht hshort heq
    apply hx.2.2 t ht hshort
    rw [← hlift, ← lift256_iterRow _ _ hlen, ← lift256_iterRow _ _ hlen, heq]

/-- The official 256-cell ring pulse has preperiod two and minimal period 384. -/
theorem ringInitialRow_exact_cycle : ExactRingCycle ringInitialRow 2 384 :=
  exactRingCycle_of_exactCycle ringInitialRow_length lift256_ringInitialRow ringInitial_exact_cycle

end Rule110GlobalDynamics
