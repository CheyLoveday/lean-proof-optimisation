import Rule110SpecCausal

/-! Image invariants of arbitrary positive Rule 110 trajectories. -/
namespace Rule110GlobalDynamics

open Rule110Causal Rule110SpecCausal

/-- The excluded five-cell word. -/
def orphan01010 : List Bool := [false, true, false, true, false]

/-- Read five consecutive values of an infinite lattice row. -/
def fiveAt (x : Row) (i : Int) : List Bool :=
  [x i, x (i + 1), x (i + 2), x (i + 3), x (i + 4)]

/-- No seven-cell predecessor can emit `01010` consecutively. -/
theorem no_local_orphan_01010 (a b c d e f g : Bool) :
    [rule110 a b c, rule110 b c d, rule110 c d e,
     rule110 d e f, rule110 e f g] ≠ orphan01010 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> decide

/-- Therefore one update has no `01010` interval at any integer site. -/
theorem step_no_orphan_01010 (x : Row) (i : Int) :
    fiveAt (step x) i ≠ orphan01010 := by
  have e1 : (i + 1) - 1 = i := by omega
  have e2 : (i + 2) - 1 = i + 1 := by omega
  have e3 : (i + 3) - 1 = i + 2 := by omega
  have e4 : (i + 4) - 1 = i + 3 := by omega
  have e5 : (i + 1) + 1 = i + 2 := by omega
  have e6 : (i + 2) + 1 = i + 3 := by omega
  have e7 : (i + 3) + 1 = i + 4 := by omega
  have e8 : (i + 4) + 1 = i + 5 := by omega
  simpa [step, fiveAt, orphan01010, e1, e2, e3, e4, e5, e6, e7, e8] using
    no_local_orphan_01010 (x (i - 1)) (x i) (x (i + 1)) (x (i + 2))
      (x (i + 3)) (x (i + 4)) (x (i + 5))

/-- Every positive-time state avoids `01010`, on every input row and at every site. -/
theorem evolve_no_orphan_01010 (t : Nat) (ht : 0 < t) (x : Row) (i : Int) :
    fiveAt (evolve t x) i ≠ orphan01010 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  exact step_no_orphan_01010 (evolve q x) i

/-- The same image invariant transported to arbitrary length-256 official rows. -/
theorem iterRow_no_orphan_01010 (t : Nat) (ht : 0 < t) (row : List Bool)
    (hlen : row.length = 256) (i : Int) :
    fiveAt (lift256 (iterRow t row)) i ≠ orphan01010 := by
  rw [lift256_iterRow t row hlen]
  exact evolve_no_orphan_01010 t ht (lift256 row) i

/-- Being the image of one Rule 110 update. -/
def InImage (y : Row) : Prop := ∃ x, step x = y

/-- A tail circuit, restricted to image states. -/
def imageTail (G : Row → Row) : Nat → Row → Row
  | 0, y => y
  | t + 1, y => imageTail G t (G y)

/-- Image-restricted agreement is sufficient for exact tail evolution. -/
theorem imageTail_eq_evolve (G : Row → Row)
    (hG : ∀ y, InImage y → G y = step y) (t : Nat) (y : Row) (hy : InImage y) :
    imageTail G t y = evolve t y := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
      change imageTail G t (G y) = step (evolve t y)
      rw [hG y hy]
      calc
        imageTail G t (step y) = evolve t (step y) := ih (step y) ⟨y, rfl⟩
        _ = step (evolve t y) := evolve_step t y

/-- Starting with step one of Rule 110 yields arbitrary valid tail lengths. -/
theorem imageTail_step_eq_evolve (G : Row → Row)
    (hG : ∀ y, InImage y → G y = step y) (t : Nat) (x : Row) :
    imageTail G t (step x) = evolve (t + 1) x := by
  calc
    imageTail G t (step x) = evolve t (step x) :=
      imageTail_eq_evolve G hG t (step x) ⟨x, rfl⟩
    _ = step (evolve t x) := evolve_step t x
    _ = evolve (t + 1) x := rfl

#check imageTail_step_eq_evolve
#print axioms imageTail_step_eq_evolve
#check iterRow_no_orphan_01010
#print axioms evolve_no_orphan_01010
#print axioms iterRow_no_orphan_01010

end Rule110GlobalDynamics
