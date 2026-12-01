import Rule110Cyclic

/-! The five local updates and the pattern starts used by the return proof. -/

namespace Workbench.Rule110AllWidths

def tile (zero i : Int) : Bool := decide (i % 4 ≠ zero)

def defects : Nat → List Int
  | 0 => [0]
  | 1 => [-1, 1]
  | 2 => [-1, 1, 2]
  | 3 => [-2, -1, 2]
  | 4 => [-3, -2, -1, 1, 3]
  | _ => [1, 3, 4]

def background (t : Nat) : Int := if t % 2 = 0 then 3 else 1

def literal (t : Nat) (i : Int) : Bool :=
  Bool.xor (tile (background t) i) ((defects t).contains i)

def phase (N : Int) (t : Nat) (i : Int) : Bool :=
  Bool.xor (tile (background t) i) ((defects t).any fun d => decide (i % N = d % N))

theorem phase_periodic {N : Int} (h4 : 4 ∣ N) (t : Nat) : Periodic N (phase N t) := by
  intro i j h
  have h' : i % 4 = j % 4 := by
    rw [← Int.emod_emod_of_dvd i h4, ← Int.emod_emod_of_dvd j h4, h]
  simp only [phase, tile, h, h']

private theorem defect_bounds {t : Nat} {d : Int} (hd : d ∈ defects t) :
    -3 ≤ d ∧ d ≤ 4 := by
  cases t with
  | zero => simp [defects] at hd; omega
  | succ t =>
    cases t with
    | zero => simp [defects] at hd; omega
    | succ t =>
      cases t with
      | zero => simp [defects] at hd; omega
      | succ t =>
        cases t with
        | zero => simp [defects] at hd; omega
        | succ t => cases t <;> simp [defects] at hd <;> omega

private theorem short_congruence {N a b : Int} (lo : -N < a - b) (hi : a - b < N)
    (h : a % N = b % N) : a = b := by
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  by_cases hsign : 0 ≤ a - b
  · rw [Int.emod_eq_of_lt hsign hi] at hz
    omega
  · have hz' : (a - b + N) % N = 0 := by rwa [Int.add_emod_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hz'
    omega

private theorem phase_eq_literal {N i : Int} (hN : 12 ≤ N)
    (lo : -6 ≤ i) (hi : i ≤ N - 4) (t : Nat) : phase N t i = literal t i := by
  unfold phase literal
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨d, hd, hcongr⟩
    have hb := defect_bounds hd
    have heq := short_congruence (by omega) (by omega) hcongr
    rwa [heq]
  · intro hi'
    exact ⟨i, hi', rfl⟩

private theorem literal_of_far {i : Int} (h : i < -3 ∨ 4 < i) (t : Nat) :
    literal t i = tile (background t) i := by
  have hi : i ∉ defects t := fun hmem => by
    have := defect_bounds hmem
    omega
  simp [literal, hi]

private theorem tile_step {i zero : Int} (hz : zero = 1 ∨ zero = 3) :
    update (tile zero) i = tile (4 - zero) i := by
  have h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have hl : (i - 1) % 4 = (i % 4 - 1) % 4 := by rw [Int.emod_sub_emod]
  have hr : (i + 1) % 4 = (i % 4 + 1) % 4 := by rw [Int.emod_add_emod]
  rcases hz with rfl | rfl <;> rcases h with h | h | h | h <;>
    simp only [update, tile, hl, hr, h] <;> decide

private theorem background_range (t : Nat) : background t = 1 ∨ background t = 3 := by
  unfold background
  split <;> simp

private theorem background_succ (t : Nat) : background (t + 1) = 4 - background t := by
  have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases h with h | h <;>
    simp [background, h, show (t + 1) % 2 = (t % 2 + 1) % 2 by omega]

private theorem literal_update {t : Nat} (ht : t < 5) (i : Int) :
    update (literal t) i = literal (t + 1) i := by
  by_cases hfar : i < -4 ∨ 5 < i
  · simp only [update, literal_of_far (by omega : i - 1 < -3 ∨ 4 < i - 1),
      literal_of_far (by omega : i < -3 ∨ 4 < i),
      literal_of_far (by omega : i + 1 < -3 ∨ 4 < i + 1)]
    rw [background_succ]
    exact tile_step (background_range t)
  · have hsite : i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨
        i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have htime : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases htime with rfl | rfl | rfl | rfl | rfl <;>
      rcases hsite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def center (N i : Int) : Int := (i + 5) % N - 5

private theorem center_residue (N i : Int) : center N i % N = i % N := by
  unfold center
  rw [Int.emod_sub_emod, show i + 5 - 5 = i by omega]

private theorem center_bounds {N : Int} (hN : 12 ≤ N) (i : Int) :
    -5 ≤ center N i ∧ center N i ≤ N - 6 := by
  have h₁ := Int.emod_nonneg (i + 5) (show N ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos (i + 5) (show 0 < N by omega)
  unfold center
  omega

/-- The finite update table applies uniformly, including across the cyclic cut. -/
theorem phase_update {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) {t : Nat} (ht : t < 5) :
    update (phase N t) = phase N (t + 1) := by
  funext i
  let j := center N i
  have hj := center_bounds hN i
  have hmod := (center_residue N i).symm
  rw [update_periodic (phase_periodic h4 t) i j hmod,
      phase_periodic h4 (t + 1) i j hmod]
  simp only [update, phase_eq_literal hN (by omega : -6 ≤ j - 1) (by omega : j - 1 ≤ N - 4),
    phase_eq_literal hN (by omega : -6 ≤ j) (by omega : j ≤ N - 4),
    phase_eq_literal hN (by omega : -6 ≤ j + 1) (by omega : j + 1 ≤ N - 4)]
  exact literal_update ht j

def pair (x : Row) (i : Int) : Prop := x i = false ∧ x (i + 1) = false

def triple (x : Row) (i : Int) : Prop := pair x i ∧ x (i + 2) = false

def isolated (x : Row) (i : Int) : Prop :=
  pair x i ∧ x (i - 1) = true ∧ x (i + 2) = true

private def pairStarts : Nat → List Int
  | 1 => []
  | 2 => [1, 2]
  | 3 => [-3, -2, 1]
  | _ => [-3]

private def tripleStarts : Nat → List Int
  | 2 => [1]
  | 3 => [-3]
  | _ => []

private def isolatedStarts : Nat → List Int
  | 3 => [1]
  | 4 => [-3]
  | _ => []

private theorem tile_no_pair (zero i : Int) : ¬ pair (tile zero) i := by
  simp only [pair, tile, decide_eq_false_iff_not, Classical.not_not]
  omega

private theorem literal_words {t : Nat} (ht0 : 1 ≤ t) (ht1 : t ≤ 4) (i : Int) :
    (pair (literal t) i ↔ i ∈ pairStarts t) ∧
    (triple (literal t) i ↔ i ∈ tripleStarts t) ∧
    (isolated (literal t) i ↔ i ∈ isolatedStarts t) := by
  have htime : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  by_cases hfar : i < -5 ∨ 5 < i
  · have hp : ¬ pair (literal t) i := by
      simp only [pair, literal_of_far (by omega : i < -3 ∨ 4 < i),
        literal_of_far (by omega : i + 1 < -3 ∨ 4 < i + 1)]
      exact tile_no_pair _ _
    rcases htime with rfl | rfl | rfl | rfl <;>
      simp [triple, isolated, hp, pairStarts, tripleStarts, isolatedStarts] <;> omega
  · have hsite : i = -5 ∨ i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨
        i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases htime with rfl | rfl | rfl | rfl <;>
      rcases hsite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [triple, isolated, pair] <;> decide

/-- Marker positions are stated modulo the width, with one common representative
for all the cells read by a word. -/
theorem phase_words {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) {t : Nat}
    (ht0 : 1 ≤ t) (ht1 : t ≤ 4) (i : Int) :
    (pair (phase N t) i ↔ center N i ∈ pairStarts t) ∧
    (triple (phase N t) i ↔ center N i ∈ tripleStarts t) ∧
    (isolated (phase N t) i ↔ center N i ∈ isolatedStarts t) := by
  let j := center N i
  have hj : -5 ≤ j ∧ j ≤ N - 6 := center_bounds hN i
  have hjmod : i % N = j % N := (center_residue N i).symm
  have atOffset (a : Int) (lo : -1 ≤ a) (hi : a ≤ 2) :
      phase N t (i + a) = literal t (j + a) := by
    rw [phase_periodic h4 t (i + a) (j + a) (by rw [Int.add_emod i, Int.add_emod j, hjmod])]
    exact phase_eq_literal hN (by omega) (by omega) t
  have h0 : phase N t i = literal t j := by simpa only [Int.add_zero] using atOffset 0 (by decide) (by decide)
  have hleft : phase N t (i - 1) = literal t (j - 1) := by
    simpa only [Int.sub_eq_add_neg] using atOffset (-1) (by decide) (by decide)
  simpa only [pair, triple, isolated, h0, atOffset 1 (by decide) (by decide),
    atOffset 2 (by decide) (by decide), hleft] using literal_words ht0 ht1 j

theorem double_at_two {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) : pair (phase N 2) 1 := by
  apply ((phase_words hN h4 (t := 2) (by decide) (by decide) 1).1).mpr
  have hc : (6 : Int) % N = 6 := Int.emod_eq_of_lt (by decide) (by omega)
  simp [center, hc, pairStarts]

theorem double_at_three {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) : pair (phase N 3) 1 := by
  apply ((phase_words hN h4 (t := 3) (by decide) (by decide) 1).1).mpr
  have hc : (6 : Int) % N = 6 := Int.emod_eq_of_lt (by decide) (by omega)
  simp [center, hc, pairStarts]

theorem double_at_four {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) : pair (phase N 4) (-3) := by
  apply ((phase_words hN h4 (t := 4) (by decide) (by decide) (-3)).1).mpr
  have hc : (2 : Int) % N = 2 := Int.emod_eq_of_lt (by decide) (by omega)
  simp [center, hc, pairStarts]

theorem no_double_at_one {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) (i : Int) :
    ¬ pair (phase N 1) i := by
  simpa [pairStarts] using (phase_words hN h4 (t := 1) (by decide) (by decide) i).1

theorem no_isolated_at_two {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) (i : Int) :
    ¬ isolated (phase N 2) i := by
  simpa [isolatedStarts] using (phase_words hN h4 (t := 2) (by decide) (by decide) i).2.2

theorem isolated_at_three {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) :
    isolated (phase N 3) 1 := by
  apply ((phase_words hN h4 (t := 3) (by decide) (by decide) 1).2.2).mpr
  have hc : (6 : Int) % N = 6 := Int.emod_eq_of_lt (by decide) (by omega)
  simp [center, hc, isolatedStarts]

theorem no_triple_at_four {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) (i : Int) :
    ¬ triple (phase N 4) i := by
  simpa [tripleStarts] using (phase_words hN h4 (t := 4) (by decide) (by decide) i).2.1

theorem triple_at_two {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) (i : Int) :
    triple (phase N 2) i ↔ i % N = 1 := by
  have hx := (phase_words hN h4 (t := 2) (by decide) (by decide) i).2.1
  simp only [tripleStarts, List.mem_singleton] at hx
  rw [hx]
  have hone : (1 : Int) % N = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  constructor
  · intro h
    rw [← center_residue, h, hone]
  · intro h
    have hc := center_bounds hN i
    apply short_congruence (N := N) (by omega) (by omega)
    rw [center_residue, h, hone]

private theorem shifted_residue (N i d : Int) :
    (i - 2) % N = d % N ↔ i % N = (d + 2) % N := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show i - 2 - d = i - (d + 2) by omega]

private theorem decide_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using h

theorem phase_five_shift (N : Int) : phase N 5 = shift 2 (phase N 2) := by
  funext i
  have hb : tile 1 i = tile 3 (i - 2) := by
    simp only [tile]
    exact decide_iff (by omega)
  change Bool.xor (tile 1 i) (([1, 3, 4] : List Int).any fun d => decide (i % N = d % N)) =
    Bool.xor (tile 3 (i - 2)) (([-1, 1, 2] : List Int).any fun d => decide ((i - 2) % N = d % N))
  simp only [hb, List.any_cons, List.any_nil, Bool.or_false]
  rw [decide_iff (shifted_residue N i (-1)), decide_iff (shifted_residue N i 1),
    decide_iff (shifted_residue N i 2)]
  rw [show (-1 : Int) + 2 = 1 by decide, show (1 : Int) + 2 = 3 by decide,
    show (2 : Int) + 2 = 4 by decide]

end Workbench.Rule110AllWidths
