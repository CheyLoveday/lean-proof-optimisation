import Spec

namespace PermanentSupportDFS

/-- Only nonzero `(column, entry)` pairs survive the per-row preprocessing. -/
def rowPairs (width : Nat) (row : List Nat) : List (Nat × Nat) :=
  ((List.range width).filter (fun j => !(row.getD j 0 == 0))).map
    (fun j => (j, row.getD j 0))

/-- Perform the trusted matching recursion using the cached row supports. -/
def rows (width : Nat) (supports : List (List (Nat × Nat))) (used : Nat) : Nat :=
  match supports with
  | [] => 1
  | ps :: pss =>
      ps.foldl (fun total p =>
        if used.testBit p.1 then total
        else total + p.2 * rows width pss (used ||| (1 <<< p.1))) 0

/-- The recursive computation is unchanged by precomputing the nonzero entries. -/
theorem rows_eq_permanentRows (width : Nat) (matrix : List (List Nat)) (used : Nat) :
    rows width (matrix.map (rowPairs width)) used = permanentRows width matrix used := by
  induction matrix generalizing used with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, rows, permanentRows]
    rw [rowPairs, List.foldl_map, List.foldl_filter]
    simp only [ih]
    apply congrArg (fun f => (List.range width).foldl f 0)
    funext total j
    by_cases h0 : row[j]?.getD 0 = 0
    · simp [h0]
    · by_cases hu : used.testBit j = true <;> simp [h0, hu]

/-- Only dimension 16 changes representation; other dimensions retain the exact spec. -/
def impl (n : Nat) : Nat :=
  if permanentDimension n = 16 then
    rows 16 ((genPermanentMatrix 16 (permanentSeed n)).map (rowPairs 16)) 0
  else permanentSpecN n

end PermanentSupportDFS

namespace Submission

def impl : Nat → Nat := PermanentSupportDFS.impl

theorem impl_correct : ∀ n, impl n = permanentSpecN n := by
  intro n
  by_cases h : permanentDimension n = 16
  · simp only [impl, PermanentSupportDFS.impl, if_pos h]
    rw [PermanentSupportDFS.rows_eq_permanentRows]
    simp [permanentSpecN, permanentSpec, h, genPermanentMatrix]
  · simp [impl, PermanentSupportDFS.impl, h]

end Submission

#print axioms Submission.impl
#print axioms Submission.impl_correct
