import Rule110PulsePhases
import Rule110SmallRings

/-! Exact cycle for the single site-zero pulse on every width 4m, m ≥ 3. -/

namespace Workbench.Rule110AllWidths

open Workbench.ReturnTime

/-- Site zero is flipped in the periodic word 1110, with the first bit at site zero. -/
def seed (m : Nat) : List Bool :=
  List.ofFn fun i : Fin (4 * m) => if i.val = 0 then false else decide (i.val % 4 ≠ 3)

@[simp] theorem seed_length (m : Nat) : (seed m).length = 4 * m :=
  List.length_ofFn

private theorem seed_eq_read (m : Nat) :
    seed m = read (4 * m) (phase (4 * (m : Int)) 0) := by
  unfold seed read
  apply congrArg List.ofFn
  funext cell
  let i := cell.val
  change (if i = 0 then false else decide (i % 4 ≠ 3)) = phase (4 * (m : Int)) 0 i
  have hi : i < 4 * m := cell.isLt
  have remEq : (i : Int) % (4 * (m : Int)) = (i : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hbackground : background 0 = 3 := by decide
  by_cases hz : i = 0
  · simp [phase, hbackground, defects, tile, hz]
  · have hmod : ((i : Int) % 4 ≠ 3) ↔ i % 4 ≠ 3 := by
      change ((i : Int) % (4 : Nat) ≠ ((3 : Nat) : Int)) ↔ i % 4 ≠ 3
      simp only [Int.ofNat_mod_ofNat]
      omega
    simp [phase, hbackground, defects, tile, remEq, hz, hmod]

private theorem orbit_phase {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N)
    (t : Nat) (ht : t ≤ 5) :
    iterate update t (phase N 0) = phase N t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change update (iterate update t (phase N 0)) = phase N (t + 1)
    rw [ih (by omega), phase_update hN h4 (by omega : t < 5)]

private theorem phase_after_two {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N)
    (r : Nat) (hr : r ≤ 3) :
    iterate update r (phase N 2) = phase N (2 + r) := by
  rw [← orbit_phase hN h4 2 (by decide), ← iterate_add]
  exact orbit_phase hN h4 _ (by omega)

private theorem displacement {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N) :
    iterate update 3 (phase N 2) = shift 2 (phase N 2) := by
  rw [phase_after_two hN h4 3 (by decide)]
  exact phase_five_shift N

private theorem pair_shift (x : Row) (s i : Int) :
    pair (shift s x) i ↔ pair x (i - s) := by
  simp only [pair, shift]
  rw [show i + 1 - s = i - s + 1 by omega]

private theorem triple_shift (x : Row) (s i : Int) :
    triple (shift s x) i ↔ triple x (i - s) := by
  simp only [triple, pair_shift, shift]
  rw [show i + 2 - s = i - s + 2 by omega]

private theorem isolated_shift (x : Row) (s i : Int) :
    isolated (shift s x) i ↔ isolated x (i - s) := by
  simp only [isolated, pair_shift, shift]
  rw [show i - 1 - s = i - s - 1 by omega, show i + 2 - s = i - s + 2 by omega]

/-- A unique start of 000 rules out any smaller spatial return of the wave. -/
private theorem spatial_return (m : Nat) (hm : 3 ≤ m) :
    LeastReturn (shift 2) (phase (4 * (m : Int)) 2) (2 * m) := by
  let N := 4 * (m : Int)
  have hN : 12 ≤ N := by omega
  have h4 : (4 : Int) ∣ N := Int.dvd_mul_right _ _
  refine ⟨by omega, ?_, ?_⟩
  · rw [shift_iterate]
    have hcast : (2 : Int) * ((2 * m : Nat) : Int) = N := by omega
    rw [hcast]
    funext i
    exact phase_periodic h4 2 (i - N) i (Int.sub_emod_right i N)
  · intro q hq hs heq
    rw [shift_iterate] at heq
    have atOne := (triple_at_two hN h4 1).mpr (Int.emod_eq_of_lt (by decide) (by omega))
    have moved : triple (shift (2 * (q : Int)) (phase N 2)) 1 := by rwa [heq]
    have hrem := (triple_at_two hN h4 _).mp ((triple_shift _ _ _).mp moved)
    have hwrap : (1 - 2 * (q : Int) + N) % N = 1 := by
      rwa [Int.add_emod_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hwrap
    omega

private theorem exclude_other_phases {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N)
    (q r : Nat) (hr : 0 < r) (hs : r < 3) :
    iterate (shift 2) q (iterate update r (phase N 2)) ≠ phase N 2 := by
  rw [shift_iterate, phase_after_two hN h4 r (by omega)]
  intro heq
  have hr' : r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl
  · let i : Int := 1 + 2 * (q : Int)
    have atShift : isolated (shift (2 * (q : Int)) (phase N 3)) i := by
      apply (isolated_shift _ _ _).mpr
      rw [show i - 2 * (q : Int) = 1 by omega]
      exact isolated_at_three hN h4
    rw [heq] at atShift
    exact no_isolated_at_two hN h4 i atShift
  · have atOne := (triple_at_two hN h4 1).mpr (Int.emod_eq_of_lt (by decide) (by omega))
    rw [← heq] at atOne
    exact no_triple_at_four hN h4 _ ((triple_shift _ _ _).mp atOne)

private theorem tail_has_pair {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N)
    (t : Nat) (ht : 2 ≤ t) : ∃ i, pair (iterate update t (phase N 0)) i := by
  let q := (t - 2) / 3
  let r := (t - 2) % 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have split : t = 2 + (3 * q + r) := by dsimp [q, r]; omega
  rw [split, iterate_add, orbit_phase hN h4 2 (by decide),
    iterate_of_displacement update (shift 2) _ 3 (update_shift 2) (displacement hN h4),
    shift_iterate, phase_after_two hN h4 r (by omega)]
  have hex : ∃ j, pair (phase N (2 + r)) j := by
    have hc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hc with h | h | h
    · rw [h]
      exact ⟨1, double_at_two hN h4⟩
    · rw [h]
      exact ⟨1, double_at_three hN h4⟩
    · rw [h]
      exact ⟨-3, double_at_four hN h4⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨j + 2 * (q : Int), (pair_shift _ _ _).mpr ?_⟩
  rwa [Int.add_sub_cancel]

private theorem no_prefix_return {N : Int} (hN : 12 ≤ N) (h4 : 4 ∣ N)
    (i : Nat) (hi : i < 2) (t : Nat) (ht : 0 < t) :
    iterate update (i + t) (phase N 0) ≠ iterate update i (phase N 0) := by
  have one : iterate update 1 (phase N 0) = phase N 1 := orbit_phase hN h4 1 (by decide)
  have noOne : ∀ u : Nat, 2 ≤ u → iterate update u (phase N 0) ≠ phase N 1 := by
    intro u hu heq
    obtain ⟨j, hj⟩ := tail_has_pair hN h4 u hu
    rw [heq] at hj
    exact no_double_at_one hN h4 j hj
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl
  · intro heq
    have atSucc := congrArg update heq
    change iterate update (0 + t + 1) (phase N 0) = iterate update 1 (phase N 0) at atSucc
    exact noOne _ (by omega) (atSucc.trans one)
  · rw [one]
    exact noOne _ (by omega)

/-- For every width 4m ≥ 12, the pinned pulse has exact preperiod two and
least period 6m under the frozen list update. -/
theorem exact_cycle (m : Nat) (hm : 3 ≤ m) :
    Workbench.Rule110SmallRings.ExactCycle (seed m) 2 (6 * m) := by
  let N := 4 * (m : Int)
  have hN : 12 ≤ N := by omega
  have h4 : (4 : Int) ∣ N := Int.dvd_mul_right _ _
  let x := phase N 0
  have hx : Periodic ((4 * m : Nat) : Int) x := by
    have hcast : ((4 * m : Nat) : Int) = N := by omega
    rw [hcast]
    exact phase_periodic h4 0
  have hn : 0 < 4 * m := by omega
  have hread (t : Nat) :
      iterate stepRow t (seed m) = read (4 * m) (iterate update t x) := by
    rw [seed_eq_read]
    exact iterate_stepRow_read hn hx t
  have hentry : iterate update 2 x = phase N 2 := orbit_phase hN h4 2 (by decide)
  have hleast := leastReturn_of_displacement update (shift 2) (phase N 2) 3 (2 * m)
    (by decide) (update_shift 2) (displacement hN h4)
    (exclude_other_phases hN h4) (spatial_return m hm)
  rw [show 3 * (2 * m) = 6 * m by omega, ← hentry] at hleast
  obtain ⟨hpos, hreturn, hshort⟩ := hleast
  change LeastReturn stepRow (iterate stepRow 2 (seed m)) (6 * m) ∧ _
  refine ⟨⟨hpos, ?_, ?_⟩, ?_⟩
  · rw [← iterate_add, hread, hread, iterate_add, hreturn]
  · intro t ht hlt heq
    rw [← iterate_add, hread, hread] at heq
    have eqRows := read_injective hn (orbit_periodic hx (2 + t)) (orbit_periodic hx 2) heq
    rw [iterate_add] at eqRows
    exact hshort t ht hlt eqRows
  · intro i hi t ht heq
    rw [← iterate_add, hread, hread] at heq
    exact no_prefix_return hN h4 i hi t ht
      (read_injective hn (orbit_periodic hx (i + t)) (orbit_periodic hx i) heq)

#check exact_cycle
#print axioms exact_cycle

end Workbench.Rule110AllWidths
