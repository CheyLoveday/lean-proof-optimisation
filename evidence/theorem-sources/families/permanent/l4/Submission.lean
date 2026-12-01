import Spec

namespace PermanentPruning

/-- The `(column, entry)` pairs of nonzero entry, exactly as in uniform support DFS. -/
def pairsOf (r : List Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | j :: js => if r.getD j 0 = 0 then pairsOf r js else (j, r.getD j 0) :: pairsOf r js

/-- Precomputed nonzero-entry lists for every row of a `d`-column matrix. -/
def dat (d : Nat) (rows : List (List Nat)) : List (List (Nat × Nat)) :=
  rows.map (fun r => pairsOf r (List.range d))

/-- Some remaining row has no column that is unused in `used`. -/
def anyBlocked (rows : List (List (Nat × Nat))) (used : Nat) : Bool :=
  rows.any (fun row => row.all (fun p => used.testBit p.1))

/-- The unguarded support-restricted traversal. -/
def permE : List (List (Nat × Nat)) → Nat → Nat
  | [], _ => 1
  | rp :: rps, used =>
      rp.foldl (fun t p =>
        if used.testBit p.1 then t
        else t + p.2 * permE rps (used ||| (1 <<< p.1))) 0

/-- A skip-only column fold is zero when every column is already used. -/
theorem foldl_zero_of_used (rps : List (List (Nat × Nat))) (used : Nat) :
    ∀ (rp : List (Nat × Nat)), (∀ p ∈ rp, used.testBit p.1 = true) →
      rp.foldl (fun t p => if used.testBit p.1 then t
        else t + p.2 * permE rps (used ||| (1 <<< p.1))) 0 = 0 := by
  intro rp h
  induction rp with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, h p (by simp), if_true]
    exact ih (fun q hq => h q (by simp [hq]))

/-- A blocked family of rows remains blocked when more columns are selected. -/
theorem anyBlocked_mono {rows : List (List (Nat × Nat))} {used extra : Nat}
    (h : anyBlocked rows used = true) : anyBlocked rows (used ||| extra) = true := by
  rw [anyBlocked, List.any_eq_true] at h ⊢
  obtain ⟨row, hrow, hall⟩ := h
  refine ⟨row, hrow, (List.all_eq_true).mpr ?_⟩
  intro p hp
  have hb : used.testBit p.1 = true := (List.all_eq_true).mp hall p hp
  simp [Nat.testBit_or, hb]

/-- If every fold step leaves the accumulator alone, the whole fold does. -/
theorem foldl_preserve {α β : Type} (l : List α) (f : β → α → β)
    (h : ∀ b x, f b x = b) : ∀ k, l.foldl f k = k := by
  intro k
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons, h k a, ih]

/-- A blocked remaining row forces the whole matching traversal to zero. -/
theorem permE_eq_zero_of_blocked :
    ∀ (used : Nat) (rows : List (List (Nat × Nat))),
      anyBlocked rows used = true → permE rows used = 0
  | used, [], h => by simp [anyBlocked] at h
  | used, rp :: rps, h => by
    cases hb : rp.all (fun p => used.testBit p.1) with
    | true =>
      exact foldl_zero_of_used rps used rp ((List.all_eq_true).mp hb)
    | false =>
      simp only [permE]
      apply foldl_preserve
      intro t p
      have htail : anyBlocked rps used = true := by
        simpa [anyBlocked, hb] using h
      have hnew : permE rps (used ||| (1 <<< p.1)) = 0 :=
        permE_eq_zero_of_blocked _ _ (anyBlocked_mono htail)
      by_cases hu : used.testBit p.1 = true <;> simp [hu, hnew]

/-- The optimized traversal rejects an immediately impossible suffix first. -/
def pruned : List (List (Nat × Nat)) → Nat → Nat
  | [], _ => 1
  | rp :: rps, used =>
      if anyBlocked (rp :: rps) used then
        0
      else
        rp.foldl (fun t p =>
          if used.testBit p.1 then t
          else t + p.2 * pruned rps (used ||| (1 <<< p.1))) 0

/-- Pointwise equality of two accumulation functions implies equality of their folds. -/
theorem foldl_step_congr {α β : Type} (l : List α) (k : β) (f g : β → α → β)
    (h : ∀ x ∈ l, ∀ b, f b x = g b x) : l.foldl f k = l.foldl g k := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..) k]
    exact ih (g k a) (fun x hx b => h x (List.mem_cons_of_mem _ hx) b)

/-- The guard removes only zero-valued subtrees: this is exact, not approximate pruning. -/
theorem pruned_eq_permE (rows : List (List (Nat × Nat))) (used : Nat) :
    pruned rows used = permE rows used := by
  induction rows generalizing used with
  | nil => rfl
  | cons rp rps ih =>
    cases hb : anyBlocked (rp :: rps) used with
    | true => simp [pruned, hb, permE_eq_zero_of_blocked]
    | false =>
      simp only [pruned, hb, Bool.false_eq_true, if_false, permE]
      apply foldl_step_congr _ 0 _ _
      intro p _ t
      by_cases hu : used.testBit p.1 = true <;> simp [hu, ih]

/-- Skipping zero entries is semantics-preserving. -/
theorem fold_pairs (l : List Nat) (r : List Nat) (used : Nat) (F : Nat → Nat) :
    ∀ k, l.foldl (fun t j => if r.getD j 0 = 0 || used.testBit j then t
                else t + r.getD j 0 * F (used ||| (1 <<< j))) k
          = (pairsOf r l).foldl (fun t p => if used.testBit p.1 then t
                else t + p.2 * F (used ||| (1 <<< p.1))) k := by
  intro k
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldl_cons]
    by_cases h0 : r.getD a 0 = 0
    · rw [pairsOf, if_pos h0, if_pos (by rw [h0]; simp)]
      rw [ih]
    · rw [pairsOf, if_neg h0]
      by_cases hb : used.testBit a = true
      · rw [if_pos (by simp [List.getD_eq_getElem?_getD, hb]), List.foldl_cons, if_pos hb]
        rw [ih]
      · rw [if_neg (by rw [List.getD_eq_getElem?_getD] at h0; simp [h0, hb]),
        List.foldl_cons, if_neg hb]
        rw [ih]

/-- Composing the exact support filter with exact blocked-row pruning. -/
theorem permanentRows_eq_pruned (d : Nat) :
    ∀ (rows : List (List Nat)) (used : Nat),
      permanentRows d rows used = pruned (dat d rows) used
  | [], _ => rfl
  | r :: rs, used => by
    have ih : ∀ u, permanentRows d rs u = pruned (dat d rs) u :=
      fun u => permanentRows_eq_pruned d rs u
    simp only [dat, List.map_cons, permanentRows, pruned_eq_permE]
    rw [fold_pairs (List.range d) r used (fun u => permanentRows d rs u) 0]
    rw [foldl_step_congr (pairsOf r (List.range d)) 0 _ _
      (fun p _ b => by rw [ih, pruned_eq_permE])]
    rfl

/-- Uniform implementation, with no dimension-specific answers or input-specific tables. -/
def impl (n : Nat) : Nat :=
  pruned (dat (permanentDimension n)
    (genPermanentMatrix (permanentDimension n) (permanentSeed n))) 0

/-- Availability in every row is not a complete matching criterion. -/
example : anyBlocked [[(1, 1)], [(1, 1)]] 0 = false := rfl

/-- Two rows sharing one column have no perfect matching despite that passing gate. -/
example : pruned [[(1, 1)], [(1, 1)]] 0 = 0 := rfl

end PermanentPruning

namespace Submission

def impl : Nat → Nat := PermanentPruning.impl

/-- Conservative pruning preserves the official mathematical permanent for every input. -/
theorem impl_correct : ∀ n, impl n = permanentSpecN n := by
  intro n
  simp only [impl, PermanentPruning.impl, permanentSpecN, permanentSpec,
    genPermanentMatrix, List.length_map, List.length_range, PermanentPruning.permanentRows_eq_pruned]

end Submission

#print axioms Submission.impl
#print axioms Submission.impl_correct
