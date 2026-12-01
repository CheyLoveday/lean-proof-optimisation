import Spec

namespace PermanentBitmaskPruning

def pairsOf (r : List Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | j :: js => if r.getD j 0 = 0 then pairsOf r js else (j, r.getD j 0) :: pairsOf r js

/-- A cached row support and its one-bit-per-column mask. -/
structure SupportRow where
  entries : List (Nat × Nat)
  mask : Nat

/-- OR is safe even if an arbitrary support contains duplicated columns. -/
def maskOf : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => maskOf ps ||| (1 <<< p.1)

/-- Each row's mask is computed once, when the matrix representation is built. -/
def supportOf (d : Nat) (row : List Nat) : SupportRow :=
  let entries := pairsOf row (List.range d)
  { entries := entries, mask := maskOf entries }

def dat (d : Nat) (rows : List (List Nat)) : List SupportRow :=
  rows.map (supportOf d)

/-- A row with no currently free nonzero column has all of its mask bits in `used`. -/
def anyMasked (rows : List SupportRow) (used : Nat) : Bool :=
  rows.any (fun r => r.mask &&& used = r.mask)

/-- Support-mask bit `j` corresponds exactly to a pair in the row for column `j`. -/
theorem testBit_maskOf : ∀ (entries : List (Nat × Nat)) (j : Nat),
    (maskOf entries).testBit j = true ↔ ∃ p ∈ entries, p.1 = j
  | [], _ => by simp [maskOf]
  | p :: ps, j => by
    simp only [maskOf, Nat.testBit_or, testBit_maskOf ps j,
      Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true]
    by_cases h : p.1 = j
    · subst j; simp
    · simp [h, List.mem_cons]

/-- Intersection with `used` contains the whole row mask exactly when all its columns are used. -/
theorem mask_all_used_iff (entries : List (Nat × Nat)) (used : Nat) :
    maskOf entries &&& used = maskOf entries ↔
      ∀ p ∈ entries, used.testBit p.1 = true := by
  constructor
  · intro h p hp
    have hm : (maskOf entries).testBit p.1 = true :=
      (testBit_maskOf entries p.1).mpr ⟨p, hp, rfl⟩
    have hb := congrArg (fun x => Nat.testBit x p.1) h
    rw [Nat.testBit_and, hm, Bool.true_and] at hb
    exact hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hm : (maskOf entries).testBit j = true
    · obtain ⟨p, hp, rfl⟩ := (testBit_maskOf entries j).mp hm
      simp [h p hp, hm]
    · simp [hm]

/-- Support mask inclusion is monotone when bits are added to the used set. -/
theorem masked_mono (m used extra : Nat) (h : m &&& used = m) :
    m &&& (used ||| extra) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hm : m.testBit j = true
  · have hu := congrArg (fun x => Nat.testBit x j) h
    rw [Nat.testBit_and, hm, Bool.true_and] at hu
    rw [Nat.testBit_or, hu, hm]
    simp
  · simp [hm]

/-- Mask monotonicity lifted to the existential suffix guard. -/
theorem anyMasked_mono {rows : List SupportRow} {used extra : Nat}
    (h : anyMasked rows used = true) : anyMasked rows (used ||| extra) = true := by
  rw [anyMasked, List.any_eq_true] at h ⊢
  obtain ⟨row, hrow, hb⟩ := h
  exact ⟨row, hrow, decide_eq_true (masked_mono row.mask used extra (of_decide_eq_true hb))⟩

/-- The unguarded support traversal, using cached masks only for pruning. -/
def permE : List SupportRow → Nat → Nat
  | [], _ => 1
  | rp :: rps, used =>
      rp.entries.foldl (fun t p =>
        if used.testBit p.1 then t
        else t + p.2 * permE rps (used ||| (1 <<< p.1))) 0

/-- A fold whose current row is entirely used is zero. -/
theorem foldl_zero_of_used (rps : List SupportRow) (used : Nat) :
    ∀ (rp : List (Nat × Nat)), (∀ p ∈ rp, used.testBit p.1 = true) →
      rp.foldl (fun t p => if used.testBit p.1 then t
        else t + p.2 * permE rps (used ||| (1 <<< p.1))) 0 = 0 := by
  intro rp h
  induction rp with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, h p (by simp), if_true]
    exact ih (fun q hq => h q (by simp [hq]))

/-- If every step leaves the accumulator alone, so does the whole fold. -/
theorem foldl_preserve {α β : Type} (l : List α) (f : β → α → β)
    (h : ∀ b x, f b x = b) : ∀ k, l.foldl f k = k := by
  intro k
  induction l generalizing k with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons, h k a, ih]

/-- A blocked row anywhere in the remaining rows makes the matching suffix zero. -/
theorem permE_eq_zero_of_masked (d : Nat) :
    ∀ (used : Nat) (rows : List (List Nat)),
      anyMasked (dat d rows) used = true → permE (dat d rows) used = 0
  | used, [], h => by simp [anyMasked, dat] at h
  | used, r :: rs, h => by
    by_cases hb : (supportOf d r).mask &&& used = (supportOf d r).mask
    · have hall : ∀ p ∈ (supportOf d r).entries, used.testBit p.1 = true :=
        (mask_all_used_iff (supportOf d r).entries used).mp hb
      exact foldl_zero_of_used (dat d rs) used (supportOf d r).entries hall
    · simp only [dat, List.map_cons, permE]
      apply foldl_preserve
      intro t p
      have htail : anyMasked (dat d rs) used = true := by
        rw [anyMasked, List.any_eq_true] at h ⊢
        obtain ⟨row, hrow, hbrow⟩ := h
        simp only [dat, List.map_cons, List.mem_cons] at hrow
        exact ⟨row, hrow.resolve_left (fun heq => hb (heq ▸ of_decide_eq_true hbrow)), hbrow⟩
      have hnew : permE (dat d rs) (used ||| (1 <<< p.1)) = 0 :=
        permE_eq_zero_of_masked d (used ||| (1 <<< p.1)) rs
          (anyMasked_mono htail)
      by_cases hu : used.testBit p.1 = true
      · simp [hu]
      · have hnew' : permE (List.map (supportOf d) rs) (used ||| (1 <<< p.1)) = 0 := by
          simpa [dat] using hnew
        rw [if_neg hu, hnew', Nat.mul_zero, Nat.add_zero]

/-- A blocked suffix is discarded; the remaining traversal uses nonzero pairs. -/
def pruned : List SupportRow → Nat → Nat
  | [], _ => 1
  | rp :: rps, used =>
      if anyMasked (rp :: rps) used then 0
      else
        rp.entries.foldl (fun t p =>
          if used.testBit p.1 then t
          else t + p.2 * pruned rps (used ||| (1 <<< p.1))) 0

/-- Fold congruence for matching accumulation steps. -/
theorem foldl_step_congr {α β : Type} (l : List α) (k : β) (f g : β → α → β)
    (h : ∀ x ∈ l, ∀ b, f b x = g b x) : l.foldl f k = l.foldl g k := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..) k]
    exact ih (g k a) (fun x hx b => h x (List.mem_cons_of_mem _ hx) b)

/-- The equation for one nonempty row, without exposing an unreduced match. -/
theorem pruned_cons (r : SupportRow) (rps : List SupportRow) (used : Nat) :
    pruned (r :: rps) used =
      if anyMasked (r :: rps) used then 0
      else r.entries.foldl (fun t p =>
        if used.testBit p.1 then t
        else t + p.2 * pruned rps (used ||| (1 <<< p.1))) 0 := by
  rfl

/-- The mask guard changes representation only, never a zero/nonzero answer. -/
theorem pruned_eq_permE (d : Nat) :
    ∀ (rows : List (List Nat)) (used : Nat), pruned (dat d rows) used = permE (dat d rows) used
  | [], _ => rfl
  | r :: rs, used => by
    have ih : ∀ u, pruned (dat d rs) u = permE (dat d rs) u :=
      fun u => pruned_eq_permE d rs u
    by_cases hb : anyMasked (supportOf d r :: List.map (supportOf d) rs) used = true
    · rw [dat, List.map_cons, pruned_cons, hb]
      exact (permE_eq_zero_of_masked d used (r :: rs)
        (by simpa only [dat, List.map_cons] using hb)).symm
    · simp only [dat, List.map_cons, pruned_cons, hb, permE]
      apply foldl_step_congr _ 0 _ _
      intro p _ t
      have ih' : ∀ u, pruned (List.map (supportOf d) rs) u =
        permE (List.map (supportOf d) rs) u := by simpa only [dat] using ih
      by_cases hu : used.testBit p.1 = true <;> simp [hu, ih']

/-- Skipping zero entries in a row fold is semantics-preserving. -/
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

/-- The official row recursion equals the unguarded support traversal. -/
theorem permanentRows_eq_permE (d : Nat) :
    ∀ (rows : List (List Nat)) (used : Nat),
      permanentRows d rows used = permE (dat d rows) used
  | [], _ => rfl
  | r :: rs, used => by
    have ih : ∀ u, permanentRows d rs u = permE (dat d rs) u :=
      fun u => permanentRows_eq_permE d rs u
    simp only [dat, List.map_cons, permanentRows, permE]
    rw [fold_pairs (List.range d) r used (fun u => permanentRows d rs u) 0]
    rw [foldl_step_congr (pairsOf r (List.range d)) 0 _ _
      (fun p _ b => by rw [ih])]
    rfl

/-- Composing the support-filtration theorem with exact mask-guard pruning. -/
theorem permanentRows_eq_pruned (d : Nat) (rows : List (List Nat)) (used : Nat) :
    permanentRows d rows used = pruned (dat d rows) used :=
  (permanentRows_eq_permE d rows used).trans (pruned_eq_permE d rows used).symm

/-! The exact alternating schedule, with the C5 mask predicate unchanged. -/

def alternating (scan : Bool) : List SupportRow → Nat → Nat
  | [], _ => 1
  | rp :: rps, used =>
      if scan && anyMasked (rp :: rps) used then 0
      else
        rp.entries.foldl (fun t p =>
          if used.testBit p.1 then t
          else t + p.2 * alternating (!scan) rps (used ||| (1 <<< p.1))) 0

/-- Uniform diagnostic computation over the actual generated matrix. -/
def diagnosticImpl (n : Nat) : Nat :=
  alternating true (dat (permanentDimension n)
    (genPermanentMatrix (permanentDimension n) (permanentSeed n))) 0

/-- Both parities of the alternating schedule equal C5's unguarded support traversal.
A skipped check exposes exactly the same recursive suffix; an executed check
removes a suffix already proved zero by C5. -/


theorem alternating_eq_permE (d : Nat) :
    ∀ (rows : List (List Nat)) (scan : Bool) (used : Nat),
      alternating scan (dat d rows) used = permE (dat d rows) used
  | [], _, _ => rfl
  | r :: rs, false, used => by
    have ih : ∀ u, alternating true (dat d rs) u = permE (dat d rs) u :=
      fun u => alternating_eq_permE d rs true u
    simp only [alternating, Bool.false_and, dat, List.map_cons, permE]
    apply foldl_step_congr _ 0 _ _
    have ih' : ∀ u, alternating true (List.map (supportOf d) rs) u =
      permE (List.map (supportOf d) rs) u := by simpa only [dat] using ih
    intro p _ total
    by_cases hu : used.testBit p.1 = true <;> simp [hu, ih']
  | r :: rs, true, used => by
    have ih : ∀ u, alternating false (dat d rs) u = permE (dat d rs) u :=
      fun u => alternating_eq_permE d rs false u
    by_cases hb : anyMasked (supportOf d r :: List.map (supportOf d) rs) used = true
    · rw [dat, List.map_cons, alternating, Bool.true_and, if_pos hb]
      exact (permE_eq_zero_of_masked d used (r :: rs)
        (by simpa only [dat, List.map_cons] using hb)).symm
    · simp only [dat, List.map_cons, alternating, Bool.true_and, permE]
      rw [if_neg hb]
      apply foldl_step_congr _ 0 _ _
      have ih' : ∀ u, alternating false (List.map (supportOf d) rs) u =
        permE (List.map (supportOf d) rs) u := by simpa only [dat] using ih
      intro p _ total
      by_cases hu : used.testBit p.1 = true <;> simp [hu, ih']

/-- The alternating implementation also equals C5's fully guarded traversal. -/
theorem alternating_eq_pruned (d : Nat) (rows : List (List Nat)) (used : Nat) :
    alternating true (dat d rows) used = pruned (dat d rows) used :=
  (alternating_eq_permE d rows true used).trans (pruned_eq_permE d rows used).symm

/-- Compose the alternating bridge with the existing C5 correctness chain. -/
theorem permanentRows_eq_alternating (d : Nat) (rows : List (List Nat)) (used : Nat) :
    permanentRows d rows used = alternating true (dat d rows) used :=
  (permanentRows_eq_pruned d rows used).trans (alternating_eq_pruned d rows used).symm

end PermanentBitmaskPruning



/-! Readable subset-table semantics, with the official DFS as the fallback.
This is initially a proof module, not yet a measured candidate. -/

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

#print axioms table_correct
#print axioms eval_correct
#print axioms table_length

end PermanentSubsetTable



namespace PermanentPackedLayer

/-- Low-to-high base-`B` digits, without assuming canonical digits. -/
def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => a + B * pack B xs

/-- Select one digit in little-endian mask order. -/
def digit (B used packed : Nat) : Nat := (packed / B ^ used) % B

private theorem and_lane {b a m x y i : Nat} (ha : a < 2 ^ b) (hm : m < 2 ^ b) :
    ((a + 2 ^ b * x) &&& (m + 2 ^ b * y)).testBit i =
    (((a &&& m) + 2 ^ b * (x &&& y)).testBit i) := by
  rw [Nat.add_comm a, Nat.add_comm m, Nat.add_comm (a &&& m),
    Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hm,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hm)]
  by_cases hi : i < b <;> simp [hi, Nat.testBit_and]

private theorem and_lane_eq {b a m x y : Nat} (ha : a < 2 ^ b) (hm : m < 2 ^ b) :
    (a + 2 ^ b * x) &&& (m + 2 ^ b * y) = (a &&& m) + 2 ^ b * (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact and_lane (x := x) (y := y) (i := i) ha hm

/-- Bitwise intersection acts independently on bounded base-`2^b` lanes. -/
theorem pack_and {b : Nat} (xs ys : List Nat)
    (ha : ∀ a ∈ xs, a < 2 ^ b) (hm : ∀ m ∈ ys, m < 2 ^ b) :
    pack (2 ^ b) (xs.zipWith (fun a m => a &&& m) ys) =
      pack (2 ^ b) xs &&& pack (2 ^ b) ys := by
  induction xs generalizing ys with
  | nil => simp [pack]
  | cons a xs ih =>
    cases ys with
    | nil => simp [pack]
    | cons m ys =>
      simp only [List.zipWith_cons_cons, pack]
      rw [ih ys (fun x hx => ha x (by simp [hx])) (fun y hy => hm y (by simp [hy]))]
      exact (and_lane_eq (x := pack (2 ^ b) xs) (y := pack (2 ^ b) ys)
        (ha a (by simp)) (hm m (by simp))).symm

/-- Division by one base digit drops the first packed coefficient. -/
private theorem pack_div_one {B a : Nat} {xs : List Nat} (hB : 0 < B) (ha : a < B) :
    pack B (a :: xs) / B = pack B xs := by
  rw [pack, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Packed division drops complete low digits, provided all supplied digits fit. -/
theorem pack_div_pow {B : Nat} (hB : 0 < B) :
    ∀ (xs : List Nat) (k : Nat), (∀ a ∈ xs, a < B) →
      pack B xs / B ^ k = pack B (xs.drop k)
  | xs, 0, _ => by simp
  | xs, k + 1, h => by
    rw [Nat.pow_succ, Nat.mul_comm (B ^ k) B, ← Nat.div_div_eq_div_mul]
    cases xs with
    | nil => simp [pack]
    | cons a xs =>
      rw [List.drop_succ_cons, pack_div_one hB (h a (by simp))]
      exact pack_div_pow hB xs k (fun x hx => h x (by simp [hx]))

/-- Scaling by a row entry scales every polynomial coefficient exactly. -/
theorem pack_mul (B r : Nat) (xs : List Nat) :
    pack B (xs.map (fun a => a * r)) = pack B xs * r := by
  induction xs with
  | nil => simp [pack]
  | cons a xs ih =>
    rw [List.map_cons, pack, pack, Nat.add_mul, ih, Nat.mul_assoc]

/-- Ordinary `getD` on an AND list, including truncated lists. -/
theorem getD_zipWith_and (xs ys : List Nat) :
    ∀ i, (xs.zipWith (fun a b => a &&& b) ys).getD i 0 =
      xs.getD i 0 &&& ys.getD i 0 := by
  induction xs generalizing ys with
  | nil => intro i; simp
  | cons a xs ih =>
    intro i
    cases ys with
    | nil => simp
    | cons b ys =>
      cases i with
      | zero => rfl
      | succ i => simp only [List.zipWith_cons_cons, List.getD_cons_succ]; exact ih ys i

private theorem pack_zero {B : Nat} {xs : List Nat} (h : ∀ a ∈ xs, a = 0) : pack B xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [pack, h a (by simp), ih (fun x hx => h x (by simp [hx])),
      Nat.zero_add, Nat.mul_zero]

/-- Missing tail digits are zero under `getD`, on any range extending the list. -/
theorem pack_getD_range {B : Nat} (xs : List Nat) (N : Nat) (hN : xs.length ≤ N) :
    pack B ((List.range N).map (fun i => xs.getD i 0)) = pack B xs := by
  induction xs generalizing N with
  | nil =>
    apply pack_zero
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rfl
  | cons a xs ih =>
    cases N with
    | zero => simp at hN
    | succ N =>
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, pack,
        List.getD_cons_zero, List.getD_cons_succ, Function.comp_def]
      rw [ih N (by simpa using hN)]

/-- A mapped pairwise sum packs to the sum of the packed operands. -/
private theorem pack_map_sum {B : Nat} {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), pack B (xs.map (fun i => f i + g i)) = pack B (xs.map f) + pack B (xs.map g)
  | [] => rfl
  | a :: xs => by
    rw [List.map_cons, List.map_cons, List.map_cons, pack, pack, pack, pack_map_sum f g xs, Nat.mul_add]
    omega

/-- Simultaneously add coefficient streams at their destinations. -/
def sumAt : List (List Nat) → Nat → Nat
  | [], _ => 0
  | column :: columns, used => column.getD used 0 + sumAt columns used

/-- Pack a sum of digit lists, including zero padding of short lists. -/
theorem pack_sumAt {B N : Nat} (columns : List (List Nat))
    (hlength : ∀ column ∈ columns, column.length ≤ N) :
    pack B ((List.range N).map (sumAt columns)) =
      columns.foldr (fun column total => pack B column + total) 0 := by
  induction columns with
  | nil => exact pack_getD_range [] N (by simp)
  | cons column columns ih =>
    simp only [sumAt, List.foldr_cons]
    rw [pack_map_sum, ih (fun c hc => hlength c (by simp [hc])),
      pack_getD_range column N (hlength column (by simp))]

end PermanentPackedLayer


namespace PermanentPackedLayer

/-- Adding bitwise-disjoint naturals is bitwise OR, including zero and carries below. -/
theorem or_eq_add_of_and_zero (x y : Nat) (h : x &&& y = 0) : x ||| y = x + y := by
  generalize hn : x + y = n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    by_cases hx0 : x = 0
    · subst x; simp; omega
    by_cases hy0 : y = 0
    · subst y; simp; omega
    have hx : 0 < x := Nat.pos_of_ne_zero hx0
    have hy : 0 < y := Nat.pos_of_ne_zero hy0
    have hxhalf : x / 2 < x := Nat.div_lt_self hx (by decide)
    have hyhalf : y / 2 < y := Nat.div_lt_self hy (by decide)
    have hlt : x / 2 + y / 2 < n := by omega
    have hzero : (x / 2) &&& (y / 2) = 0 := by
      rw [← Nat.and_div_two, h, Nat.zero_div]
    have ih' := ih (x / 2 + y / 2) hlt (x / 2) (y / 2) hzero rfl
    have hdiv : (x ||| y) / 2 = x / 2 + y / 2 := by
      rw [Nat.or_div_two]
      exact ih'
    have hmod : (x ||| y) % 2 = x % 2 + y % 2 := by
      rw [show (2 : Nat) = 2 ^ 1 by decide, Nat.or_mod_two_pow]
      have hc := Nat.mod_two_eq_zero_or_one x
      have hd := Nat.mod_two_eq_zero_or_one y
      have hz := h
      rcases hc with hc | hc <;> rcases hd with hd | hd
      · simp [hc, hd]
      · simp [hc, hd]
      · simp [hc, hd]
      · have hm : x % 2 &&& y % 2 = 0 := by
          rw [← Nat.and_mod_two_pow (n := 1), hz]
        simp [hc, hd] at hm
    calc
      x ||| y = (x ||| y) / 2 * 2 + (x ||| y) % 2 := by
        exact (Nat.div_add_mod' (x ||| y) 2).symm
      _ = (x / 2 + y / 2) * 2 + (x % 2 + y % 2) := by rw [hdiv, hmod]
      _ = n := by
        have hx' := Nat.div_add_mod x 2
        have hy' := Nat.div_add_mod y 2
        omega

end PermanentPackedLayer


namespace PermanentPackedLayer

/-- Full `B`-bit lanes whose destination has column `j` clear. -/
def keepMaskDigits (B w j : Nat) : List Nat :=
  (List.range (2 ^ w)).map (fun used => if used.testBit j then 0 else B - 1)

/-- The arithmetic destination coefficient list for one actual column contribution. -/
def columnDigits (B w : Nat) (table row : List Nat) (j : Nat) : List Nat :=
  ((table.drop (2 ^ j)).zipWith (fun a m => a &&& m) (keepMaskDigits B w j)).map
    (fun a => a * row.getD j 0)

/-- The proposed optimized contribution: shift, retain whole lanes and multiply. -/
def packedColumn (w B packed : Nat) (row : List Nat) (j : Nat) : Nat :=
  ((packed / B ^ (2 ^ j)) &&& pack B (keepMaskDigits B w j)) * row.getD j 0

/-- Sum the actual column contributions; no iteration or candidate is claimed here. -/
def packedNext (w B packed : Nat) (row : List Nat) : Nat :=
  ((List.range w).map (packedColumn w B packed row)).sum

private theorem getD_drop (xs : List Nat) (k i : Nat) :
    (xs.drop k).getD i 0 = xs.getD (k + i) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_keepMaskDigits {B w j used : Nat} (h : used < 2 ^ w) :
    (keepMaskDigits B w j).getD used 0 = if used.testBit j then 0 else B - 1 := by
  unfold keepMaskDigits
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h),
    List.getElem_map, List.getElem_range]
  rfl

private theorem getD_map_mul (xs : List Nat) (r : Nat) :
    ∀ i, (xs.map (fun a => a * r)).getD i 0 = xs.getD i 0 * r := by
  induction xs with
  | nil => intro i; simp
  | cons a xs ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => simpa using ih i

/-- The destination coefficient reads from the shifted table in mask order. -/
theorem getD_columnDigits {B w : Nat} (table row : List Nat) (j used : Nat)
    (h : used < 2 ^ w) :
    (columnDigits B w table row j).getD used 0 =
      (table.getD (2 ^ j + used) 0 &&&
        (if used.testBit j then 0 else B - 1)) * row.getD j 0 := by
  unfold columnDigits
  rw [getD_map_mul, getD_zipWith_and, getD_drop, getD_keepMaskDigits h]

private theorem columnDigits_length {B w : Nat} (table row : List Nat) (j : Nat) :
    (columnDigits B w table row j).length ≤ 2 ^ w := by
  simp only [columnDigits, keepMaskDigits, List.length_map, List.length_zipWith,
    List.length_range]
  exact Nat.min_le_right _ _

private theorem table_getD_bound {B : Nat} (table : List Nat) (hB : 1 < B)
    (h : ∀ a ∈ table, a < B) (i : Nat) : table.getD i 0 < B := by
  by_cases hi : i < table.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact h table[i] (List.getElem_mem hi)
  · have hi' : table.length ≤ i := Nat.le_of_not_gt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi', Nat.zero_lt_of_lt hB]

private theorem or_bit_eq_add {used j : Nat} (h : used.testBit j = false) :
    used ||| (1 <<< j) = 2 ^ j + used := by
  have hand : used &&& 2 ^ j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : j = i
    · subst i; simp [h]
    · simp [hi]
  rw [Nat.one_shiftLeft, or_eq_add_of_and_zero _ _ hand]
  omega

private theorem advance_add_one {b w : Nat} (table row : List Nat) (j used total : Nat)
    (hused : used < 2 ^ w) (hinput : ∀ a ∈ table, a < 2 ^ b) (hb : 0 < b) :
    PermanentSubsetTable.advance table row used total j =
      total + (columnDigits (2 ^ b) w table row j).getD used 0 := by
  rw [getD_columnDigits table row j used hused]
  by_cases hentry : row.getD j 0 = 0
  · simp only [PermanentSubsetTable.advance, hentry, Nat.mul_zero]
    simp
  by_cases hbit : used.testBit j = true
  · simp [PermanentSubsetTable.advance, hbit]
  have hbit' : used.testBit j = false := by cases hbv : used.testBit j <;> simp_all
  have ha := table_getD_bound table (Nat.one_lt_two_pow (by omega)) hinput (2 ^ j + used)
  simp only [hbit', Bool.false_eq_true, if_false, Nat.and_two_pow_sub_one_of_lt_two_pow ha,
    or_bit_eq_add hbit', PermanentSubsetTable.advance, hentry, Nat.mul_comm]
  rw [if_neg (by decide)]

/-- Fold the trusted layer as a plain sum of unbounded column coefficients. -/
private theorem fold_layer_eq_sumAt {b w : Nat} (table row : List Nat) (used total : Nat)
    (js : List Nat) (hused : used < 2 ^ w) (hinput : ∀ a ∈ table, a < 2 ^ b) (hb : 0 < b) :
    js.foldl (PermanentSubsetTable.advance table row used) total =
      total + sumAt (js.map (columnDigits (2 ^ b) w table row)) used := by
  induction js generalizing total with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, ih (PermanentSubsetTable.advance table row used total j),
      List.map_cons, sumAt, advance_add_one table row j used total hused hinput hb,
      Nat.add_assoc]

/-- The trusted layer is precisely the unbounded coefficient sum of these columns. -/
theorem layer_eq_sumAt {b w : Nat} (table row : List Nat) (used : Nat)
    (hused : used < 2 ^ w) (hinput : ∀ a ∈ table, a < 2 ^ b) (hb : 0 < b) :
    PermanentSubsetTable.layer w table row used =
      sumAt ((List.range w).map (columnDigits (2 ^ b) w table row)) used := by
  unfold PermanentSubsetTable.layer
  simpa using fold_layer_eq_sumAt table row used 0 (List.range w) hused hinput hb

private theorem keepMaskDigits_bound {b w j : Nat} :
    ∀ m ∈ keepMaskDigits (2 ^ b) w j, m < 2 ^ b := by
  intro m hm
  obtain ⟨used, _, rfl⟩ := List.mem_map.mp hm
  by_cases h : used.testBit j = true
  · simp [h, Nat.pow_pos Nat.zero_lt_two]
  · have hf : used.testBit j = false := by cases hbv : used.testBit j <;> simp_all
    simp only [hf, Bool.false_eq_true, if_false]
    exact Nat.sub_lt (Nat.pow_pos Nat.zero_lt_two) (by decide)

/-- Shift/mask/multiply computes exactly the packed one-column coefficient list. -/
theorem packedColumn_eq_pack {b w : Nat} (table row : List Nat) (j : Nat)
    (hinput : ∀ a ∈ table, a < 2 ^ b) :
    packedColumn w (2 ^ b) (pack (2 ^ b) table) row j =
      pack (2 ^ b) (columnDigits (2 ^ b) w table row j) := by
  unfold packedColumn columnDigits
  rw [pack_div_pow (Nat.pow_pos Nat.zero_lt_two) table (2 ^ j) hinput, pack_mul,
    pack_and _ _ (fun a ha => hinput a (List.mem_of_mem_drop ha)) keepMaskDigits_bound]

private theorem foldr_pack_sum {B : Nat} (columns : List (List Nat)) :
    columns.foldr (fun column total => pack B column + total) 0 =
      (columns.map (pack B)).sum := by
  induction columns with
  | nil => rfl
  | cons c cs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

/-- One complete column-to-layer round, not an iterative packed candidate. -/
theorem packedNext_eq_pack_next {b w : Nat} (table row : List Nat)
    (hinput : ∀ a ∈ table, a < 2 ^ b) (hb : 0 < b) :
    packedNext w (2 ^ b) (pack (2 ^ b) table) row =
      pack (2 ^ b) (PermanentSubsetTable.next w table row) := by
  have hlayer : PermanentSubsetTable.next w table row =
      (List.range (2 ^ w)).map (sumAt ((List.range w).map
        (columnDigits (2 ^ b) w table row))) := by
    unfold PermanentSubsetTable.next
    apply List.map_congr_left
    intro used hused
    exact layer_eq_sumAt table row used (List.mem_range.mp hused) hinput hb
  rw [hlayer, pack_sumAt _ (by
    intro column hcolumn
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcolumn
    exact columnDigits_length table row j), foldr_pack_sum]
  unfold packedNext
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact packedColumn_eq_pack table row j hinput

/-- Every bounded input digit survives extraction at its own index. -/
theorem digit_pack {B used : Nat} (table : List Nat) (hB : 0 < B)
    (hinput : ∀ a ∈ table, a < B) :
    digit B used (pack B table) = table.getD used 0 % B := by
  unfold digit
  rw [pack_div_pow hB table used hinput]
  have hget : (table.drop used).getD 0 0 = table.getD used 0 := by
    rw [getD_drop, Nat.add_zero]
  rw [← hget]
  cases hdrop : table.drop used with
  | nil => simp [pack]
  | cons a xs =>
    have ha : a < B := hinput a (List.mem_of_mem_drop (by rw [hdrop]; simp))
    rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    exact (Nat.mod_eq_of_lt ha).symm

/-- Strict bounds on every destination sum make the packed digit carry-free. -/
theorem digit_packedNext {b w : Nat} (table row : List Nat)
    (_hlength : table.length = 2 ^ w) (hb : 0 < b)
    (hinput : ∀ a ∈ table, a < 2 ^ b)
    (houtput : ∀ used, used < 2 ^ w → PermanentSubsetTable.layer w table row used < 2 ^ b)
    (used : Nat) (hused : used < 2 ^ w) :
    digit (2 ^ b) used (packedNext w (2 ^ b) (pack (2 ^ b) table) row) =
      PermanentSubsetTable.layer w table row used := by
  have hnext : ∀ a ∈ PermanentSubsetTable.next w table row, a < 2 ^ b := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact houtput i (List.mem_range.mp hi)
  rw [packedNext_eq_pack_next table row hinput hb, digit_pack _ (Nat.pow_pos Nat.zero_lt_two) hnext,
    PermanentSubsetTable.getD_next hused, Nat.mod_eq_of_lt (houtput used hused)]

/-- `w = 0`: there are no contributions and the only initial table entry is read. -/
example (table row : List Nat) : PermanentSubsetTable.layer 0 table row 0 = 0 := rfl
example (row : List Nat) : packedNext 0 4 (pack 4 [3]) row = 0 := rfl

/-- A fully used mask receives no new column contribution. -/
example : PermanentSubsetTable.layer 2 [1, 2, 3, 4] [7, 5] 3 = 0 := by decide

example : PermanentSubsetTable.layer 2 [1, 2, 3, 4] [7, 5] 2 = 28 := by decide

/-- The supplied radix counterexample fits its inputs but fails the complete output bound. -/
example : PermanentSubsetTable.layer 2 [0, 1, 1, 0] [2, 2] 0 = 4 := by decide
example : ¬ PermanentSubsetTable.layer 2 [0, 1, 1, 0] [2, 2] 0 < 4 := by decide
example : digit 4 0 (packedNext 2 4 (pack 4 [0, 1, 1, 0]) [2, 2]) = 0 := by decide

/-- Truncation and the wrong source direction are distinct checks, not exercised universal proofs. -/
example : [5].getD 1 0 = 0 := rfl
example : PermanentSubsetTable.layer 1 [1, 3] [1] 0 = 3 := by decide
example : [1, 3].getD (0 ||| (1 <<< 0)) 0 = 3 := rfl
example : [1, 3].getD 0 0 ≠ PermanentSubsetTable.layer 1 [1, 3] [1] 0 := by decide


end PermanentPackedLayer

namespace PermanentPackedLayer

/-- In bits, the column source shift is exactly `b * 2^j`, as in the proposed implementation. -/
theorem packedColumn_shift_eq {b w : Nat} (table row : List Nat) (j : Nat) :
    packedColumn w (2 ^ b) (pack (2 ^ b) table) row j =
      (((pack (2 ^ b) table) >>> (b * 2 ^ j)) &&&
        pack (2 ^ b) (keepMaskDigits (2 ^ b) w j)) * row.getD j 0 := by
  unfold packedColumn
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]


end PermanentPackedLayer
namespace PermanentPackedLayer
end PermanentPackedLayer

#print axioms PermanentPackedLayer.packedColumn_shift_eq
#print axioms PermanentPackedLayer.packedColumn_eq_pack
#print axioms PermanentPackedLayer.packedNext_eq_pack_next
#print axioms PermanentPackedLayer.digit_packedNext


namespace PermanentPackedLayer


private theorem advance_le {w : Nat} (table row : List Nat) (used j total M : Nat)
    (hj : j < w) (hu : used < 2 ^ w) (ht : ∀ i, i < 2 ^ w → table.getD i 0 ≤ M)
    (he : row.getD j 0 ≤ 1) :
    PermanentSubsetTable.advance table row used total j ≤ total + M := by
  have hnew : used ||| (1 <<< j) < 2 ^ w := by
    have hbit : (1 : Nat) <<< j < 2 ^ w := by
      rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right (by omega) hj
    exact Nat.or_lt_two_pow hu hbit
  have hmul : row.getD j 0 * table.getD (used ||| (1 <<< j)) 0 ≤ M := by
    calc
      row.getD j 0 * table.getD (used ||| (1 <<< j)) 0
          ≤ row.getD j 0 * M := Nat.mul_le_mul_left _ (ht _ hnew)
      _ ≤ 1 * M := Nat.mul_le_mul_right _ he
      _ = M := Nat.one_mul M
  rw [PermanentSubsetTable.advance]
  by_cases hguard : (decide (row.getD j 0 = 0) || used.testBit j) = true
  · rw [if_pos hguard]
    omega
  rw [if_neg hguard]
  omega

private theorem fold_advance_le {w : Nat} (table row : List Nat) (used M : Nat)
    (hu : used < 2 ^ w) (ht : ∀ i, i < 2 ^ w → table.getD i 0 ≤ M)
    (he : ∀ j, row.getD j 0 ≤ 1) :
    ∀ (cols : List Nat) (total : Nat), (∀ j ∈ cols, j < w) →
      cols.foldl (PermanentSubsetTable.advance table row used) total ≤ total + cols.length * M
  | [], _, _ => by simp
  | j :: cols, total, hj => by
    have ih := fold_advance_le table row used M hu ht he cols
      (PermanentSubsetTable.advance table row used total j)
      (fun k hk => hj k (by simp [hk]))
    have ha := advance_le table row used j total M (hj j (by simp)) hu ht (he j)
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Every new table layer is bounded by the old bound multiplied by the width. -/
theorem layer_le {w : Nat} (table row : List Nat) (used M : Nat)
    (hu : used < 2 ^ w) (ht : ∀ i, i < 2 ^ w → table.getD i 0 ≤ M)
    (he : ∀ j, row.getD j 0 ≤ 1) :
    PermanentSubsetTable.layer w table row used ≤ w * M := by
  unfold PermanentSubsetTable.layer
  have h := fold_advance_le table row used M hu ht he (List.range w) 0
    (fun j hj => List.mem_range.mp hj)
  simpa using h

/-- After `k` processed rows, no table entry can exceed `w^k`. This is a
conservative sum bound, not a claimed sharper count of represented permutations. -/
theorem table_entry_le_pow : (w : Nat) → ∀ (rows : List (List Nat)),
    (∀ r ∈ rows, ∀ j, r.getD j 0 ≤ 1) → rows.length ≤ w →
    ∀ used, used < 2 ^ w → (PermanentSubsetTable.table w rows).getD used 0 ≤ w ^ rows.length
  | w, [], _, _, used, hu => by
    have heq : (PermanentSubsetTable.table w []).getD used 0 = w ^ 0 := by
      rw [show PermanentSubsetTable.table w [] = List.replicate (2 ^ w) 1 by rfl,
        PermanentSubsetTable.getD_replicate hu, Nat.pow_zero]
    exact Nat.le_of_eq heq
  | w, row :: rows, hrow, hlen, used, hu => by
    have htail : ∀ r ∈ rows, ∀ j, r.getD j 0 ≤ 1 := by
      intro r hr j
      exact hrow r (by simp [hr]) j
    have hlen' : rows.length ≤ w := by
      rw [List.length_cons] at hlen
      omega
    have prev := table_entry_le_pow w rows htail hlen' used hu
    rw [show PermanentSubsetTable.table w (row :: rows) =
      PermanentSubsetTable.next w (PermanentSubsetTable.table w rows) row by
        simp [PermanentSubsetTable.table, PermanentSubsetTable.next]]
    rw [PermanentSubsetTable.getD_next hu]
    have h := layer_le (PermanentSubsetTable.table w rows) row used (w ^ rows.length)
      hu (fun i hi => table_entry_le_pow w rows htail hlen' i hi) (hrow row (by simp))
    simpa [Nat.pow_succ, Nat.mul_comm] using h

/-- The chosen radix strictly exceeds every reachable table coefficient. -/
theorem table_entry_lt_radix (w : Nat) (rows : List (List Nat))
    (hrow : ∀ r ∈ rows, ∀ j, r.getD j 0 ≤ 1) (hlen : rows.length ≤ w)
    (used : Nat) (hu : used < 2 ^ w) :
    (PermanentSubsetTable.table w rows).getD used 0 < 2 ^ (w * w + 1) := by
  cases w with
  | zero =>
    have hrows : rows = [] := by simpa using hlen
    subst rows
    have h := PermanentSubsetTable.getD_replicate hu
    simp [PermanentSubsetTable.table] at h ⊢
    omega
  | succ w =>
    have hw : 0 < w + 1 := Nat.succ_pos w
    have hpow : (w + 1) ^ (w + 1) ≤ 2 ^ ((w + 1) * (w + 1)) := by
      have hle := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self (n := w + 1)) (w + 1)
      simpa [Nat.pow_mul] using hle
    have hstrict : (w + 1) ^ (w + 1) < 2 ^ ((w + 1) * (w + 1) + 1) := by
      have hexp : 2 ^ ((w + 1) * (w + 1)) < 2 ^ ((w + 1) * (w + 1) + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      omega
    calc
      (PermanentSubsetTable.table (w + 1) rows).getD used 0 ≤ (w + 1) ^ rows.length :=
        table_entry_le_pow (w + 1) rows hrow hlen used hu
      _ ≤ (w + 1) ^ (w + 1) := Nat.pow_le_pow_right hw hlen
      _ < 2 ^ ((w + 1) * (w + 1) + 1) := hstrict

private theorem table_entries_lt_radix (w : Nat) (rows : List (List Nat))
    (hrow : ∀ r ∈ rows, ∀ j, r.getD j 0 ≤ 1) (hlen : rows.length ≤ w) :
    ∀ a ∈ PermanentSubsetTable.table w rows, a < 2 ^ (w * w + 1) := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi' : i < 2 ^ w := by
    have htlen := PermanentSubsetTable.table_length w rows
    omega
  have ht := table_entry_lt_radix w rows hrow hlen i hi'
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using ht

/-- Packed initialisation and iteration over the ordinary reversed row fold. -/
def packedRows (w : Nat) (rows : List (List Nat)) : Nat :=
  rows.reverse.foldl (fun packed row => packedNext w (2 ^ (w * w + 1)) packed row)
    (pack (2 ^ (w * w + 1)) (List.replicate (2 ^ w) 1))

/-- Extract the empty-mask entry from the packed final state. -/
def packedEvaluation (w : Nat) (rows : List (List Nat)) : Nat :=
  digit (2 ^ (w * w + 1)) 0 (packedRows w rows)

/-- Composition of the frozen one-layer representation theorem through every row. -/
theorem packedRows_eq_pack_table (w : Nat) (rows : List (List Nat))
    (hrow : ∀ r ∈ rows, ∀ j, r.getD j 0 ≤ 1) (hlen : rows.length ≤ w) :
    packedRows w rows = pack (2 ^ (w * w + 1)) (PermanentSubsetTable.table w rows) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have htail : ∀ r ∈ rows, ∀ j, r.getD j 0 ≤ 1 := by
      intro r hr j
      exact hrow r (by simp [hr]) j
    have hlen' : rows.length ≤ w := by
      rw [List.length_cons] at hlen
      omega
    rw [show packedRows w (row :: rows) = packedNext w (2 ^ (w * w + 1))
        (packedRows w rows) row by simp [packedRows]]
    rw [ih htail hlen']
    rw [show PermanentSubsetTable.table w (row :: rows) =
      PermanentSubsetTable.next w (PermanentSubsetTable.table w rows) row by
        simp [PermanentSubsetTable.table, PermanentSubsetTable.next]]
    exact packedNext_eq_pack_next _ _ (table_entries_lt_radix w rows htail hlen') (by omega)

/-- Initialise/iterate/extract, for any bounded row family with unit entries. -/
theorem packedEvaluation_correct (w : Nat) (rows : List (List Nat))
    (hrow : ∀ r ∈ rows, ∀ j, r.getD j 0 ≤ 1) (hlen : rows.length ≤ w) :
    packedEvaluation w rows = permanentRows w rows 0 := by
  cases w with
  | zero =>
    have hrows : rows = [] := by simpa using hlen
    subst rows
    rfl
  | succ w =>
    unfold packedEvaluation
    rw [packedRows_eq_pack_table _ _ hrow hlen,
      digit_pack (PermanentSubsetTable.table (w + 1) rows)
      (B := 2 ^ ((w + 1) * (w + 1) + 1)) (used := 0) (Nat.pow_pos (by decide : 0 < 2)) (table_entries_lt_radix _ _ hrow hlen),
      Nat.mod_eq_of_lt (table_entry_lt_radix _ rows hrow hlen 0 (Nat.two_pow_pos _))]
    exact PermanentSubsetTable.eval_correct (w + 1) rows

/-- Every official matrix entry is either zero or one, including low dimensions. -/
theorem permanentEntry_le_one (dimension seed i j : Nat) : permanentEntry dimension seed i j ≤ 1 := by
  unfold permanentEntry
  by_cases h : dimension < 3
  · simp [h]
  · simp [h]
    split <;> simp

/-- Truncated lookup in a generated row is bounded by one. -/
theorem genPermanentRow_getD_le_one (dimension seed i j : Nat) :
    (genPermanentRow dimension seed i).getD j 0 ≤ 1 := by
  by_cases hj : j < dimension
  · unfold genPermanentRow
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [genPermanentRow] using hj),
      List.getElem_map, List.getElem_range]
    exact permanentEntry_le_one dimension seed i j
  · have hlen : (genPermanentRow dimension seed i).length ≤ j := by
      simpa [genPermanentRow] using Nat.le_of_not_gt hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

/-- The generated matrix satisfies the unit-entry recursion premise. -/
theorem genPermanentMatrix_entries_le_one (dimension seed : Nat) :
    ∀ r ∈ genPermanentMatrix dimension seed, ∀ j, r.getD j 0 ≤ 1 := by
  intro r hr j
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact genPermanentRow_getD_le_one dimension seed i j

end PermanentPackedLayer



namespace Submission

/-- Small dimensions use the bounded packed subset table. -/
private def packedSmall (n : Nat) : Nat :=
  let dimension := permanentDimension n
  PermanentPackedLayer.packedEvaluation dimension
    (genPermanentMatrix dimension (permanentSeed n))

/-- Above the small bounded regime, use the already proved alternating C5 chain. -/
def impl (n : Nat) : Nat :=
  let dimension := permanentDimension n
  if dimension ≤ 6 then packedSmall n else PermanentBitmaskPruning.diagnosticImpl n

theorem impl_correct : ∀ n, impl n = permanentSpecN n := by
  intro n
  unfold impl
  dsimp only
  split <;> rename_i hsmall
  · unfold packedSmall
    rw [PermanentPackedLayer.packedEvaluation_correct _ _
      (PermanentPackedLayer.genPermanentMatrix_entries_le_one _ _) (by simp [genPermanentMatrix])]
    simp [permanentSpecN, permanentSpec, genPermanentMatrix]
  · simp [PermanentBitmaskPruning.diagnosticImpl, permanentSpecN, permanentSpec,
      genPermanentMatrix, PermanentBitmaskPruning.permanentRows_eq_alternating]

end Submission

#print axioms PermanentPackedLayer.table_entry_lt_radix
#print axioms PermanentPackedLayer.packedRows_eq_pack_table
#print axioms PermanentPackedLayer.packedEvaluation_correct
#print axioms Submission.impl
#print axioms Submission.impl_correct

