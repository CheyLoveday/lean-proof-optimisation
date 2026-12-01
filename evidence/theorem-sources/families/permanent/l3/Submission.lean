import Spec

namespace Submission

/-- The `(column, entry)` pairs of nonzero entry, scanning the given columns. -/
def pairsOf (r : List Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | j :: js => if r.getD j 0 = 0 then pairsOf r js else (j, r.getD j 0) :: pairsOf r js

/-- Precomputed nonzero-entry lists for every row of a `d`-column matrix. -/
def dat (d : Nat) (rows : List (List Nat)) : List (List (Nat × Nat)) :=
  rows.map (fun r => pairsOf r (List.range d))

/-- Depth-first traversal over the precomputed nonzero columns only. -/
def permE : List (List (Nat × Nat)) → Nat → Nat
  | [], _ => 1
  | rp :: rps, used =>
      rp.foldl (fun t p =>
        if used.testBit p.1 then t
        else t + p.2 * permE rps (used ||| (1 <<< p.1))) 0

theorem foldl_step_congr {α β : Type} (l : List α) (k : β) (f g : β → α → β)
    (h : ∀ x ∈ l, ∀ b, f b x = g b x) : l.foldl f k = l.foldl g k := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons]
      rw [h a (List.mem_cons_self ..) k]
      exact ih (g k a) (fun x hx b => h x (List.mem_cons_of_mem _ hx) b)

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
        · rw [if_neg (by rw [List.getD_eq_getElem?_getD] at h0; simp [h0, hb]), List.foldl_cons, if_neg hb]
          rw [ih]

theorem permanentRows_eq_permE (d : Nat) :
    ∀ (rows : List (List Nat)) (used : Nat),
      permanentRows d rows used = permE (dat d rows) used
  | [], _ => rfl
  | r :: rs, used => by
      have ih : ∀ u, permanentRows d rs u = permE (dat d rs) u :=
        fun u => permanentRows_eq_permE d rs u
      simp only [dat, List.map_cons, permE, permanentRows]
      rw [fold_pairs (List.range d) r used (fun u => permanentRows d rs u) 0]
      rw [foldl_step_congr (pairsOf r (List.range d)) 0 _ _
        (fun p _ b => by rw [ih])]
      rfl

def impl (n : Nat) : Nat :=
  permE (dat (permanentDimension n)
    (genPermanentMatrix (permanentDimension n) (permanentSeed n))) 0

theorem impl_correct : ∀ n, impl n = permanentSpecN n := by
  intro n
  simp only [impl, permanentSpecN, permanentSpec, genPermanentMatrix, List.length_map,
    List.length_range, permanentRows_eq_permE]

end Submission
