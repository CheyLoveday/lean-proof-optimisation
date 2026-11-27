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

/-- `2 ^ n` has exactly bit `n` set. Proved from the division-free bit lemmas so
that the `omega`-based library proof of `Nat.testBit_two_pow` is not pulled into
the correctness closure. -/
theorem testBit_two_pow' (n m : Nat) : (2 ^ n).testBit m = decide (n = m) := by
  by_cases h : n = m
  · subst h
    have h1 := Nat.testBit_two_pow_add_eq 0 n
    rw [Nat.add_zero, Nat.zero_testBit] at h1
    rw [h1]
    simp
  · rcases Nat.lt_or_gt_of_ne h with hlt | hlt
    · rw [Nat.testBit_lt_two_pow (Nat.pow_lt_pow_of_lt (by decide) hlt)]
      simp [h]
    · have h' := Nat.testBit_two_pow_add_gt hlt 0
      rw [Nat.add_zero, Nat.zero_testBit] at h'
      rw [h']
      simp [h]

/-- Support-mask bit `j` corresponds exactly to a pair in the row for column `j`. -/
theorem testBit_maskOf : ∀ (entries : List (Nat × Nat)) (j : Nat),
    (maskOf entries).testBit j = true ↔ ∃ p ∈ entries, p.1 = j
  | [], _ => by simp [maskOf]
  | p :: ps, j => by
    simp only [maskOf, Nat.testBit_or, testBit_maskOf ps j,
      Nat.one_shiftLeft, testBit_two_pow', Bool.or_eq_true]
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

namespace Submission

/-- The root-scanned alternating traversal, with the universal correctness bridge. -/
def impl : Nat → Nat := PermanentBitmaskPruning.diagnosticImpl

/-- The exact alternating schedule computes the trusted permanent for every packed input. -/
theorem impl_correct : ∀ n, impl n = permanentSpecN n := by
  intro n
  simp only [impl, PermanentBitmaskPruning.diagnosticImpl, permanentSpecN, permanentSpec,
    genPermanentMatrix, List.length_map, List.length_range,
    PermanentBitmaskPruning.permanentRows_eq_alternating]

end Submission

#print axioms PermanentBitmaskPruning.alternating_eq_permE
#print axioms PermanentBitmaskPruning.alternating_eq_pruned
#print axioms PermanentBitmaskPruning.permanentRows_eq_alternating
#print axioms Submission.impl
#print axioms Submission.impl_correct
