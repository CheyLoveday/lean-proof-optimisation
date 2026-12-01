import Lean

/-! A displacement equation gives a period once phase and spatial returns are known. -/

namespace Workbench.ReturnTime

def iterate (step : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => step (iterate step t x)

theorem iterate_add (step : α → α) (a b : Nat) (x : α) :
    iterate step (a + b) x = iterate step b (iterate step a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change step (iterate step (a + b) x) = step (iterate step b (iterate step a x))
    exact congrArg step ih

theorem iterate_commutes (step translate : α → α)
    (commutes : ∀ x, step (translate x) = translate (step x)) (t : Nat) (x : α) :
    iterate step t (translate x) = translate (iterate step t x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate, ih, commutes]

private theorem iterates_commute (step translate : α → α)
    (commutes : ∀ x, step (translate x) = translate (step x)) (q r : Nat) (x : α) :
    iterate step r (iterate translate q x) = iterate translate q (iterate step r x) := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [iterate, iterate_commutes step translate commutes, ih]

private theorem displacement_blocks (step translate : α → α) (wave : α) (k : Nat)
    (commutes : ∀ x, step (translate x) = translate (step x))
    (displacement : iterate step k wave = translate wave) (q : Nat) :
    iterate step (k * q) wave = iterate translate q wave := by
  induction q with
  | zero => simp only [Nat.mul_zero, iterate]
  | succ q ih =>
    rw [Nat.mul_succ, iterate_add, ih, iterates_commute step translate commutes, displacement]
    exact iterate_commutes translate translate (fun _ => rfl) q wave

theorem iterate_of_displacement (step translate : α → α) (wave : α) (k : Nat)
    (commutes : ∀ x, step (translate x) = translate (step x))
    (displacement : iterate step k wave = translate wave) (q r : Nat) :
    iterate step (k * q + r) wave = iterate translate q (iterate step r wave) := by
  rw [iterate_add, displacement_blocks step translate wave k commutes displacement q,
    iterates_commute step translate commutes]

def LeastReturn (step : α → α) (x : α) (p : Nat) : Prop :=
  0 < p ∧ iterate step p x = x ∧
    ∀ t : Nat, 0 < t → t < p → iterate step t x ≠ x

/--
Turn a k-step displacement into the least return time. The phase exclusion is
quantified over every iterated translation, and the spatial return is minimal.
-/
theorem leastReturn_of_displacement (step translate : α → α) (wave : α) (k d : Nat)
    (hk : 0 < k)
    (commutes : ∀ x, step (translate x) = translate (step x))
    (displacement : iterate step k wave = translate wave)
    (exclude_phase : ∀ q r : Nat, 0 < r → r < k →
      iterate translate q (iterate step r wave) ≠ wave)
    (spatial : LeastReturn translate wave d) :
    LeastReturn step wave (k * d) := by
  rcases spatial with ⟨hd, spatial_return, exclude_spatial⟩
  refine ⟨Nat.mul_pos hk hd, ?_, ?_⟩
  · have blocks := iterate_of_displacement step translate wave k commutes displacement d 0
    simpa only [Nat.add_zero, iterate] using blocks.trans spatial_return
  · intro t positive short returns
    let q := t / k
    let r := t % k
    have hr : r < k := Nat.mod_lt t hk
    have split : t = k * q + r :=
      (Nat.mod_add_div t k).symm.trans (Nat.add_comm r (k * q))
    have phase_return : iterate translate q (iterate step r wave) = wave := by
      rw [← iterate_of_displacement step translate wave k commutes displacement, ← split]
      exact returns
    by_cases zero : r = 0
    · have hprod : t = k * q := by simpa only [zero, Nat.add_zero] using split
      have hq : 0 < q := Nat.pos_of_ne_zero (by
        intro h
        rw [h, Nat.mul_zero] at hprod
        exact (Nat.ne_of_gt positive) hprod)
      have hqd : q < d :=
        Nat.lt_of_mul_lt_mul_left (show k * q < k * d from hprod ▸ short)
      exact exclude_spatial q hq hqd (by simpa only [zero, iterate] using phase_return)
    · exact exclude_phase q r (Nat.pos_of_ne_zero zero) hr phase_return

end Workbench.ReturnTime
