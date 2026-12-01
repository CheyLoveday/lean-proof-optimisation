import Spec

namespace PermanentSubsetTable
/-- One column of a row layer, with the suffix table substituted for recursion. -/
def advance (table row : List Nat) (used total j : Nat) : Nat :=
  let entry := row.getD j 0
  if entry = 0 || used.testBit j then
    total
  else
    total + entry * table.getD (used ||| (1 <<< j)) 0

/-- Value of the new layer at `used`. -/
def layer (w : Nat) (table row : List Nat) (used : Nat) : Nat :=
  (List.range w).foldl (advance table row used) 0

/-- A full, dense table indexed by the low `w` bits of the used-column mask. -/
def next (w : Nat) (table row : List Nat) : List Nat :=
  (List.range (2 ^ w)).map (layer w table row)

/-- Process the rows in reverse order, sharing each complete suffix table. -/
def table (w : Nat) (rows : List (List Nat)) : List Nat :=
  rows.reverse.foldl (next w) (List.replicate (2 ^ w) 1)

/-- The computed permanent is the table entry for the empty used-column mask. -/
def eval (w : Nat) (rows : List (List Nat)) : Nat :=
  (table w rows).getD 0 0

/-- The empty suffix contributes one below every in-range mask. -/
theorem getD_replicate {i n : Nat} (h : i < n) :
    (List.replicate n (1 : Nat)).getD i 0 = 1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h]
  rfl

/-- An in-range lookup in a mapped range reduces to the mapping function. -/
theorem getD_next {w : Nat} {table row : List Nat} {used : Nat} (h : used < 2 ^ w) :
    (next w table row).getD used 0 = layer w table row used := by
  unfold next
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h), List.getElem_map, List.getElem_range]
  rfl

/-- A fold whose per-column functions agree is unchanged. -/
theorem fold_congr {cols : List Nat} {f g : Nat → Nat → Nat}
    (h : ∀ total j, j ∈ cols → f total j = g total j) :
    ∀ total, cols.foldl f total = cols.foldl g total := by
  induction cols with
  | nil => intro total; rfl
  | cons j js ih =>
    intro total
    simp only [List.foldl_cons]
    rw [h total j (by simp)]
    exact ih (fun t k hk => h t k (by simp [hk])) _

/-- Central invariant: a reversed row fold tabulates precisely `permanentRows`. -/
theorem table_correct (w : Nat) (rows : List (List Nat)) :
    ∀ used, used < 2 ^ w → (table w rows).getD used 0 = permanentRows w rows used := by
  induction rows with
  | nil =>
    intro used hused
    simpa [table, permanentRows] using getD_replicate hused
  | cons row rows ih =>
    intro used hused
    rw [show table w (row :: rows) = next w (table w rows) row by
      simp [table, next]]
    rw [getD_next hused]
    apply fold_congr
    intro total j hj
    have hjw : j < w := List.mem_range.mp hj
    have hbit : (1 : Nat) <<< j < 2 ^ w := by
      rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right (by omega) hjw
    have hnew : used ||| (1 <<< j) < 2 ^ w := Nat.or_lt_two_pow hused hbit
    unfold advance
    rw [ih (used ||| (1 <<< j)) hnew]

/-- The table entry at zero is the permanent computed by the trusted traversal. -/
theorem eval_correct (w : Nat) (rows : List (List Nat)) :
    eval w rows = permanentRows w rows 0 := by
  unfold eval
  exact table_correct w rows 0 (Nat.two_pow_pos w)

/-- Every fold next preserves the table width. -/
theorem fold_next_length (w : Nat) (init : List Nat) (rev : List (List Nat))
    (h : init.length = 2 ^ w) : (rev.foldl (next w) init).length = 2 ^ w := by
  induction rev generalizing init with
  | nil => exact h
  | cons row rows ih =>
    apply ih
    simp [next]

/-- The final table has exactly one cell per subset. -/
theorem table_length (w : Nat) (rows : List (List Nat)) : (table w rows).length = 2 ^ w := by
  exact fold_next_length w (List.replicate (2 ^ w) 1) rows.reverse (by simp)


end PermanentSubsetTable

namespace Submission

/-- A shared subset table at dimension 16; all other dimensions stay exact. -/
def impl (n : Nat) : Nat :=
  if permanentDimension n = 16 then
    PermanentSubsetTable.eval 16 (genPermanentMatrix 16 (permanentSeed n))
  else
    permanentSpecN n

theorem impl_correct : ∀ n, impl n = permanentSpecN n := by
  intro n
  by_cases h : permanentDimension n = 16
  · simp only [impl, if_pos h]
    rw [PermanentSubsetTable.eval_correct]
    simp [permanentSpecN, permanentSpec, h, genPermanentMatrix]
  · simp [impl, h]

end Submission

/-- Finite fallback-boundary checks; these are not the universal correctness theorem. -/
example : Submission.impl 0 = 1 := rfl
example : Submission.impl (1 <<< 32) = 1 := rfl
example : Submission.impl (2 <<< 32 ||| 12345) = 2 := rfl
example : Submission.impl 16 = 1 := rfl

#print axioms Submission.impl
#print axioms Submission.impl_correct
