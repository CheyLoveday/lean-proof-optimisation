import Spec

/-!
# Rule 110: semantic reference layer for the official `Spec.stepRow`

The locked specification `Spec.stepRow` is list-and-index heavy: on a row of
length `n` it reads cell `i` as

`rule110 (row.getD ((i + n - 1) % n) false) (row.getD i false) (row.getD ((i + 1) % n) false)`.

This module pins that description down as a theorem for every positive width
`n` (not only `n = 256`), and bridges it to the `Fin n → Bool` ("a row of `n`
cells") formulation in which cyclic-predecessor automata are naturally stated,
so that path/counting statements on `Fin n` transfer to the official
specification verbatim.  Small-width controls (`n = 1, 2, 3` exactly, plus the
image cardinalities `1, 2, 5, 10, 22` for `n = 1..5`) fix the left/right
orientation and the wrap-around convention.

The pinned toolchain is Lean 4.33.1 with only core Lean available, so the
development is core-only; `firstOccCount` below plays the role of `List.dedup`.
-/

namespace Rule110SpecBridge

/-! ## 1. The local Rule 110 table -/

/-- Rule 110 in algebraic normal form: `(b ∨ c) ⊕ (a ∧ b ∧ c)`. -/
theorem rule110_eq_xor (a b c : Bool) :
    rule110 a b c = Bool.xor (b || c) (a && b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Rule 110 is `b ⊕ c` for left neighbour `1` and `b ∨ c` for left neighbour `0`. -/
theorem rule110_eq_ite (a b c : Bool) :
    rule110 a b c = (if a then Bool.xor b c else b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The zero rows of the table are exactly `000`, `100` and `111`. -/
theorem rule110_eq_false_iff (a b c : Bool) :
    (rule110 a b c = false) ↔ (b = c ∧ (a = true ∨ b = false)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- The table is not left/right symmetric, so the orientation of the
neighbours in `Spec.stepRow` is not cosmetic. -/
theorem rule110_orientation :
    rule110 false false true = true ∧ rule110 true false false = false := by
  decide

/-- A uniform triple maps to `0`, for either bit. -/
theorem rule110_self (b : Bool) : rule110 b b b = false := by
  cases b <;> rfl

theorem rule110_left_zero (b c : Bool) : rule110 false b c = (b || c) := by
  cases b <;> cases c <;> rfl

theorem rule110_left_one (b c : Bool) : rule110 true b c = Bool.xor b c := by
  cases b <;> cases c <;> rfl

theorem rule110_left_one_right_zero (b : Bool) : rule110 true b false = b := by
  cases b <;> rfl

/-! ## 2. `Spec.stepRow` at an arbitrary width -/

theorem length_stepRow (row : List Bool) : (stepRow row).length = row.length := by
  simp [stepRow]

/-- The official update in `getD` form, at an index inside the row. -/
theorem getD_stepRow_of_lt (row : List Bool) (i : Nat) (hi : i < row.length) :
    (stepRow row).getD i false =
      rule110 (row.getD ((i + row.length - 1) % row.length) false)
              (row.getD i false)
              (row.getD ((i + 1) % row.length) false) := by
  rw [List.getD_eq_getElem?_getD]
  simp only [stepRow, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The official update, read at an index inside the row. -/
theorem getElem_stepRow (row : List Bool) (i : Nat) (hi : i < (stepRow row).length) :
    (stepRow row)[i] =
      rule110 (row.getD ((i + row.length - 1) % row.length) false)
              (row.getD i false)
              (row.getD ((i + 1) % row.length) false) := by
  rw [List.getElem_eq_getD (h := hi) false]
  exact getD_stepRow_of_lt row i (by rw [length_stepRow] at hi; simpa using hi)

/-- Outside the row the official update reads `false`. -/
theorem getD_stepRow_of_ge (row : List Bool) (i : Nat) (hi : row.length ≤ i) :
    (stepRow row).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_stepRow]; exact hi)]
  rfl

/-- Complete `getD` description of one official cyclic update. -/
theorem getD_stepRow (row : List Bool) (i : Nat) :
    (stepRow row).getD i false =
      if i < row.length then
        rule110 (row.getD ((i + row.length - 1) % row.length) false)
                (row.getD i false)
                (row.getD ((i + 1) % row.length) false)
      else false := by
  by_cases hi : i < row.length
  · rw [if_pos hi, getD_stepRow_of_lt row i hi]
  · rw [if_neg hi]
    exact getD_stepRow_of_ge row i (by omega)

/-- The wrap-around cell `0` of one official update: its left neighbour is the
*last* cell.  This is the point where the cyclic ring closes. -/
theorem getD_stepRow_zero (row : List Bool) (hpos : 0 < row.length) :
    (stepRow row).getD 0 false =
      rule110 (row.getD (row.length - 1) false) (row.getD 0 false)
              (row.getD (1 % row.length) false) := by
  rw [getD_stepRow_of_lt row 0 hpos]
  have h0 : (0 + row.length - 1) % row.length = row.length - 1 := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [h0]

/-! ## 3. Cyclic neighbours at width `n` -/

/-- Index of the left neighbour of cell `i` in a cyclic row of width `n`. -/
def prevIdx (n i : Nat) : Nat := (i + n - 1) % n

/-- Index of the right neighbour of cell `i` in a cyclic row of width `n`. -/
def nextIdx (n i : Nat) : Nat := (i + 1) % n

theorem prevIdx_lt {n : Nat} (hn : 0 < n) (i : Nat) : prevIdx n i < n :=
  Nat.mod_lt _ hn

theorem nextIdx_lt {n : Nat} (hn : 0 < n) (i : Nat) : nextIdx n i < n :=
  Nat.mod_lt _ hn

theorem prevIdx_zero {n : Nat} (hn : 0 < n) : prevIdx n 0 = n - 1 := by
  unfold prevIdx
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

theorem nextIdx_of_lt {n i : Nat} (hi : i + 1 < n) : nextIdx n i = i + 1 := by
  unfold nextIdx
  rw [Nat.mod_eq_of_lt hi]

theorem prevIdx_succ {n i : Nat} (hi : i + 1 < n) : prevIdx n (i + 1) = i := by
  unfold prevIdx
  have h : i + 1 + n - 1 = i + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem nextIdx_last {n : Nat} (hn : 0 < n) : nextIdx n (n - 1) = 0 := by
  unfold nextIdx
  rw [show n - 1 + 1 = n by omega, Nat.mod_self]

/-- The official update at width `n`, in `getD` form. -/
theorem getD_stepRow_of_length {n : Nat} (row : List Bool) (hlen : row.length = n)
    (i : Nat) (hi : i < n) :
    (stepRow row).getD i false =
      rule110 (row.getD (prevIdx n i) false) (row.getD i false)
              (row.getD (nextIdx n i) false) := by
  rw [getD_stepRow_of_lt row i (by omega), hlen]
  rfl

/-- Cell-by-cell form of one official update on an explicit width-`n` row. -/
theorem stepRow_eq_iff {n : Nat} (x y : List Bool) (hx : x.length = n) :
    stepRow x = y ↔ y.length = n ∧ ∀ i : Fin n,
      y.getD i.val false =
        rule110 (x.getD (prevIdx n i.val) false) (x.getD i.val false)
                (x.getD (nextIdx n i.val) false) := by
  constructor
  · intro h
    subst h
    refine ⟨?_, ?_⟩
    · rw [length_stepRow, hx]
    · intro i
      exact getD_stepRow_of_length x hx i.val i.isLt
  · rintro ⟨hy, hp⟩
    apply List.ext_getElem
    · rw [length_stepRow, hx, hy]
    · intro i h1 h2
      have hi : i < n := by have h := h2; rw [hy] at h; exact h
      rw [List.getElem_eq_getD (h := h1) false, List.getElem_eq_getD (h := h2) false,
        getD_stepRow_of_length x hx i hi]
      exact (hp ⟨i, hi⟩).symm

/-! ## 4. The `List Bool` ↔ `Fin n → Bool` bridge -/

theorem getD_ofFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (List.ofFn f).getD i false = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

/-- Every width-`n` row is the list of its own cells. -/
theorem ofFn_getD {n : Nat} (row : List Bool) (hlen : row.length = n) :
    List.ofFn (fun i : Fin n => row.getD i.val false) = row := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    rw [List.getElem_ofFn h1, List.getElem_eq_getD (h := h2) false]

/-- `List.ofFn` is injective on `Fin n → Bool`. -/
theorem ofFn_inj {n : Nat} {f g : Fin n → Bool} (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have h1 : (List.ofFn f)[i.val]? = (List.ofFn g)[i.val]? := by rw [h]
  rw [List.getElem?_ofFn, List.getElem?_ofFn] at h1
  simp only [dif_pos i.isLt, Option.some.injEq] at h1
  exact h1

/-- Pointwise form of one official update on a `Fin n`-indexed row. -/
theorem stepRow_ofFn_getD {n : Nat} (hn : 0 < n) (f : Fin n → Bool) (i : Fin n) :
    (stepRow (List.ofFn f)).getD i.val false =
      rule110 (f ⟨prevIdx n i.val, prevIdx_lt hn i.val⟩) (f i)
              (f ⟨nextIdx n i.val, nextIdx_lt hn i.val⟩) := by
  rw [getD_stepRow_of_length (List.ofFn f) List.length_ofFn i.val i.isLt,
    getD_ofFn _ _ (prevIdx_lt hn i.val), getD_ofFn _ _ i.isLt,
    getD_ofFn _ _ (nextIdx_lt hn i.val)]

/-- **The semantic bridge.**  One official `Spec.stepRow` at width `n` is
exactly the cellwise Rule 110 map with cyclic neighbours, on `Fin n → Bool`. -/
theorem stepRow_ofFn {n : Nat} (hn : 0 < n) (f : Fin n → Bool) :
    stepRow (List.ofFn f) =
      List.ofFn (fun i : Fin n =>
        rule110 (f ⟨prevIdx n i.val, prevIdx_lt hn i.val⟩) (f i)
                (f ⟨nextIdx n i.val, nextIdx_lt hn i.val⟩)) := by
  apply List.ext_getElem
  · rw [length_stepRow, List.length_ofFn, List.length_ofFn]
  · intro i h1 h2
    have hi : i < n := by rw [length_stepRow] at h1; simpa using h1
    rw [List.getElem_eq_getD (h := h1) false,
      stepRow_ofFn_getD hn f ⟨i, hi⟩, List.getElem_ofFn h2]

/-! ## 5. Finite rows of a given width -/

/-- All rows of width `n`, in a redundant but exhaustive enumeration. -/
def rows : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (rows n).map (fun r => false :: r) ++ (rows n).map (fun r => true :: r)

theorem mem_rows {n : Nat} : ∀ {r : List Bool}, r ∈ rows n ↔ r.length = n := by
  induction n with
  | zero =>
      intro r
      cases r <;> simp [rows]
  | succ n ih =>
      intro r
      cases r with
      | nil => simp [rows]
      | cons b t =>
          cases b <;> simp [rows, ih]

theorem length_of_mem_rows {n : Nat} {r : List Bool} (h : r ∈ rows n) : r.length = n :=
  mem_rows.mp h

theorem mem_rows_of_length {n : Nat} {r : List Bool} (h : r.length = n) : r ∈ rows n :=
  mem_rows.mpr h

/-- Number of distinct entries of a list of rows: count the entries that differ
from every earlier entry.  (Core-only stand-in for `List.dedup`.) -/
def firstOccCount (l : List (List Bool)) : Nat :=
  ((List.range l.length).filter (fun i =>
    (List.range i).all (fun j => l[j]? != l[i]?))).length

/-! ## 6. Small-width controls (explicit, exhaustive at each width) -/

/-- Width one: both cells map to `0`. -/
theorem stepRow_singleton (b : Bool) : stepRow [b] = [false] := by
  cases b <;> rfl

theorem stepRow_length_one (row : List Bool) (h : row.length = 1) : stepRow row = [false] := by
  obtain ⟨b, rfl⟩ : ∃ b, row = [b] := by
    match row, h with
    | [b], _ => exact ⟨b, rfl⟩
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  exact stepRow_singleton b

/-- Width one: `0` has two distinct predecessors, `0` and `1`. -/
theorem width_one_two_predecessors :
    stepRow [false] = [false] ∧ stepRow [true] = [false] ∧
      ([false] : List Bool) ≠ [true] :=
  ⟨rfl, rfl, by decide⟩

/-- Width one: the update is not injective. -/
theorem width_one_not_injective :
    ¬ (∀ x y : List Bool, x.length = 1 → y.length = 1 → stepRow x = stepRow y → x = y) := by
  intro h
  have hc := h [false] [true] rfl rfl rfl
  exact absurd hc (by decide)

/-- Width one: `1` is not in the image, so the width-one update is not bijective. -/
theorem width_one_not_surjective (row : List Bool) (h : row.length = 1) :
    stepRow row ≠ [true] := by
  rw [stepRow_length_one row h]
  decide

/-- Width two, cellwise. -/
theorem stepRow_pair (a b : Bool) : stepRow [a, b] = [rule110 b a b, rule110 a b a] := by
  cases a <;> cases b <;> rfl

/-- Width two: the image is `{00, 11}`. -/
theorem stepRow_length_two (row : List Bool) (h : row.length = 2) :
    stepRow row = [false, false] ∨ stepRow row = [true, true] := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, row = [a, b] := by
    match row, h with
    | [a, b], _ => exact ⟨a, b, rfl⟩
    | [], h => simp at h
    | [_], h => simp at h
    | _ :: _ :: _ :: _, h => simp at h
  rw [stepRow_pair]
  cases a <;> cases b <;> decide

/-- Width two: the two predecessors of `00` are `00` and `11`. -/
theorem width_two_two_predecessors :
    stepRow [false, false] = [false, false] ∧ stepRow [true, true] = [false, false] ∧
      ([false, false] : List Bool) ≠ [true, true] :=
  ⟨rfl, rfl, by decide⟩

/-- Width two: not injective, although surjective onto `{00, 11}`. -/
theorem width_two_not_injective :
    stepRow ([false, true] : List Bool) = stepRow [true, false] := by decide

/-- Width three: the exact five-element image. -/
def imageThree : List (List Bool) :=
  [[false, false, false], [false, true, true], [true, false, true],
   [true, true, false], [true, true, true]]

theorem stepRow_length_three (row : List Bool) (h : row.length = 3) :
    stepRow row ∈ imageThree := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, row = [a, b, c] := by
    match row, h with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], h => simp at h
    | _ :: _ :: _ :: _ :: _, h => simp at h
  cases a <;> cases b <;> cases c <;> decide

theorem imageThree_nodup : imageThree.Nodup := by decide

theorem imageThree_length : imageThree.length = 5 := by decide

/-- Orientation control: reversing the row does not commute with the official
update, so left/right neighbour conventions cannot be swapped. -/
theorem stepRow_reverse_orientation :
    stepRow [false, false, true] = [false, true, true] ∧
      stepRow [true, false, false] = [true, false, true] := by
  decide

/-- Exact image cardinalities at widths `1..5`: `1, 2, 5, 10, 22`. -/
theorem image_card_one : firstOccCount ((rows 1).map stepRow) = 1 := by decide

theorem image_card_two : firstOccCount ((rows 2).map stepRow) = 2 := by decide

theorem image_card_three : firstOccCount ((rows 3).map stepRow) = 5 := by decide

theorem image_card_four : firstOccCount ((rows 4).map stepRow) = 10 := by decide

theorem image_card_five : firstOccCount ((rows 5).map stepRow) = 22 := by decide


/-! ## 7. The predecessor fibre as an enumerated set (core Lean has no `Finset`) -/

theorem nodup_map_cons (b : Bool) :
    ∀ {l : List (List Bool)}, l.Nodup → (l.map (fun r => b :: r)).Nodup
  | [], _ => by simp
  | x :: t, h => by
      rw [List.map_cons, List.nodup_cons]
      have ht : t.Nodup := (List.nodup_cons.mp h).2
      have hx : x ∉ t := (List.nodup_cons.mp h).1
      refine ⟨?_, nodup_map_cons b ht⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨r, hr, heq⟩ := hmem
      have hxr : x = r := by
        have hrx : r = x := by simpa using heq
        exact hrx.symm
      exact hx (by rw [hxr]; exact hr)

theorem rows_nodup : ∀ n : Nat, (rows n).Nodup
  | 0 => by simp [rows]
  | n + 1 => by
      rw [rows, List.nodup_append]
      refine ⟨nodup_map_cons false (rows_nodup n), nodup_map_cons true (rows_nodup n), ?_⟩
      intro a ha b hb
      rw [List.mem_map] at ha hb
      obtain ⟨r, _, rfl⟩ := ha
      obtain ⟨s, _, rfl⟩ := hb
      intro h
      have h' := h
      rw [List.cons.injEq] at h'
      exact Bool.noConfusion h'.1

theorem rows_length : ∀ n : Nat, (rows n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      rw [rows, List.length_append, List.length_map, List.length_map, rows_length n,
        Nat.pow_succ, Nat.mul_two]

/-- The width-`n` predecessor fibre of `y`, enumerated as a duplicate-free list
of the rows of width `n` that `Spec.stepRow` sends to `y`.  Because `rows n` is
duplicate free (`rows_nodup`) and contains exactly the width-`n` rows
(`mem_rows`), `(fibre n y).length` *is* the cardinality of the predecessor set
`{x : List Bool | x.length = n ∧ stepRow x = y}`. -/
def fibre (n : Nat) (y : List Bool) : List (List Bool) :=
  (rows n).filter (fun x => decide (stepRow x = y))

theorem mem_fibre {n : Nat} {y x : List Bool} :
    x ∈ fibre n y ↔ x.length = n ∧ stepRow x = y := by
  unfold fibre
  rw [List.mem_filter, mem_rows, decide_eq_true_eq]

theorem nodup_filter {p : List Bool → Bool} :
    ∀ {l : List (List Bool)}, l.Nodup → (l.filter p).Nodup
  | [], _ => by simp
  | x :: t, h => by
      have ht : t.Nodup := (List.nodup_cons.mp h).2
      have hx : x ∉ t := (List.nodup_cons.mp h).1
      by_cases hp : p x = true
      · rw [List.filter_cons_of_pos hp, List.nodup_cons]
        exact ⟨fun hmem => hx (List.mem_filter.mp hmem).1, nodup_filter ht⟩
      · rw [List.filter_cons_of_neg hp]
        exact nodup_filter ht

theorem fibre_nodup (n : Nat) (y : List Bool) : (fibre n y).Nodup :=
  nodup_filter (rows_nodup n)

theorem fibre_length_le (n : Nat) (y : List Bool) : (fibre n y).length ≤ 2 ^ n := by
  unfold fibre
  rw [← rows_length n]
  exact List.length_filter_le _ _

/-- Concrete fibre cardinality at width one: `0` has exactly two predecessors. -/
theorem fibre_one_zero : (fibre 1 [false]).length = 2 := by decide

/-- At width two the fibre of `00` is `{00, 11}`, of size two. -/
theorem fibre_two_zero : (fibre 2 [false, false]).length = 2 := by decide

/-- At width two the fibre of `11` is `{01, 10}`, of size two. -/
theorem fibre_two_three : (fibre 2 [true, true]).length = 2 := by decide

/-! ## 8. Every positive width has a two-element predecessor fibre -/

theorem getD_replicate (n : Nat) (a : Bool) (i : Nat) :
    (List.replicate n a).getD i false = if i < n then a else false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : i < n <;> simp [h]

/-- The all-zero row is a fixed point of the official update at every width. -/
theorem stepRow_replicate_false (n : Nat) :
    stepRow (List.replicate n false) = List.replicate n false := by
  apply List.ext_getElem
  · simp [length_stepRow]
  · intro i h1 h2
    have hi : i < n := by rw [length_stepRow, List.length_replicate] at h1; exact h1
    have hn : 0 < n := by omega
    rw [List.getElem_eq_getD (h := h1) false,
      getD_stepRow_of_length (List.replicate n false) (by simp) i hi,
      List.getElem_eq_getD (h := h2) false]
    simp [rule110, hi, prevIdx_lt hn i, nextIdx_lt hn i]

/-- The all-one row maps to the all-zero row at every positive width. -/
theorem stepRow_replicate_true {n : Nat} (hn : 0 < n) :
    stepRow (List.replicate n true) = List.replicate n false := by
  apply List.ext_getElem
  · simp [length_stepRow]
  · intro i h1 h2
    have hi : i < n := by rw [length_stepRow, List.length_replicate] at h1; exact h1
    rw [List.getElem_eq_getD (h := h1) false,
      getD_stepRow_of_length (List.replicate n true) (by simp) i hi,
      List.getElem_eq_getD (h := h2) false]
    simp [rule110, hi, prevIdx_lt hn i, nextIdx_lt hn i]

/-- **At every positive width the official update has a fibre of size two**:
`0^n` and `1^n` are distinct predecessors of `0^n`.  In particular `Spec.stepRow`
is not injective at any positive cyclic width, so the global update is never a
bijection. -/
theorem width_all_two_predecessors (n : Nat) (hn : 0 < n) :
    stepRow (List.replicate n false) = List.replicate n false ∧
    stepRow (List.replicate n true) = List.replicate n false ∧
    List.replicate n false ≠ List.replicate n true := by
  refine ⟨stepRow_replicate_false n, stepRow_replicate_true hn, ?_⟩
  intro h
  have hc := congrArg (fun l : List Bool => l[0]?) h
  rw [List.getElem?_replicate, List.getElem?_replicate, if_pos hn, if_pos hn] at hc
  exact Bool.noConfusion (Option.some.inj hc)

/-! ## 9. Exact images at widths four and five -/

/-- `(rows n).all p = true` propagates to every width-`n` row. -/
theorem all_rows {n : Nat} {p : List Bool → Bool} (h : (rows n).all p = true) :
    ∀ r : List Bool, r.length = n → p r = true := by
  intro r hr
  exact (List.all_eq_true.mp h) r (mem_rows_of_length hr)

/-- The ten distinct width-four outputs of the official update. -/
def imageFour : List (List Bool) :=
  [
   [false, false, false, false], [false, false, true, true], [false, true, true, false],
   [false, true, true, true], [true, false, false, true], [true, false, true, true],
   [true, true, false, false], [true, true, false, true], [true, true, true, false],
   [true, true, true, true],
  ]

/-- The twenty-two distinct width-five outputs of the official update. -/
def imageFive : List (List Bool) :=
  [
   [false, false, false, false, false], [false, false, false, true, true], [false, false, true, true, false],
   [false, false, true, true, true], [false, true, false, true, true], [false, true, true, false, false],
   [false, true, true, false, true], [false, true, true, true, false], [false, true, true, true, true],
   [true, false, false, false, true], [true, false, false, true, true], [true, false, true, false, true],
   [true, false, true, true, false], [true, false, true, true, true], [true, true, false, false, false],
   [true, true, false, false, true], [true, true, false, true, false], [true, true, false, true, true],
   [true, true, true, false, false], [true, true, true, false, true], [true, true, true, true, false],
   [true, true, true, true, true],
  ]

theorem imageFour_nodup : imageFour.Nodup := by decide

theorem imageFour_length : imageFour.length = 10 := by decide

theorem imageFive_nodup : imageFive.Nodup := by decide

theorem imageFive_length : imageFive.length = 22 := by decide

/-- Every width-four row maps into `imageFour`. -/
theorem imageFour_cover (row : List Bool) (h : row.length = 4) : stepRow row ∈ imageFour :=
  of_decide_eq_true (all_rows (p := fun r => decide (stepRow r ∈ imageFour)) (by decide) row h)

/-- Every width-five row maps into `imageFive`. -/
theorem imageFive_cover (row : List Bool) (h : row.length = 5) : stepRow row ∈ imageFive :=
  of_decide_eq_true (all_rows (p := fun r => decide (stepRow r ∈ imageFive)) (by decide) row h)

/-- Every listed width-four output is attained. -/
theorem imageFour_attained (y : List Bool) (hy : y ∈ imageFour) : 0 < (fibre 4 y).length :=
  of_decide_eq_true
    ((List.all_eq_true.mp (by decide : imageFour.all (fun z => decide (0 < (fibre 4 z).length)) = true)) y hy)

/-- Every listed width-five output is attained. -/
theorem imageFive_attained (y : List Bool) (hy : y ∈ imageFive) : 0 < (fibre 5 y).length :=
  of_decide_eq_true
    ((List.all_eq_true.mp (by decide : imageFive.all (fun z => decide (0 < (fibre 5 z).length)) = true)) y hy)

/-- The width-four fibres partition the `2^4` rows. -/
theorem fibre_sum_four : ((rows 4).map (fun y => (fibre 4 y).length)).sum = 2 ^ 4 := by decide

/-- The width-five fibres partition the `2^5` rows. -/
theorem fibre_sum_five : ((rows 5).map (fun y => (fibre 5 y).length)).sum = 2 ^ 5 := by decide

/-- The width-one fibres partition the `2` rows. -/
theorem fibre_sum_one : ((rows 1).map (fun y => (fibre 1 y).length)).sum = 2 ^ 1 := by decide

/-- The width-two fibres partition the `4` rows. -/
theorem fibre_sum_two : ((rows 2).map (fun y => (fibre 2 y).length)).sum = 2 ^ 2 := by decide

/-- The width-three fibres partition the `8` rows. -/
theorem fibre_sum_three : ((rows 3).map (fun y => (fibre 3 y).length)).sum = 2 ^ 3 := by decide

/-- The width-one fibre of `1` is empty: only `0` is in the width-one image. -/
theorem fibre_one_one : (fibre 1 [true]).length = 0 := by decide

/-- Width-two fibre table, first empty entry. -/
theorem fibre_two_one : (fibre 2 [false, true]).length = 0 := by decide

/-- Width-two fibre table, second empty entry. -/
theorem fibre_two_two : (fibre 2 [true, false]).length = 0 := by decide

/-- Width-three predecessor weights, matching the independent scalar check:
`000 ↦ 2`, `011 ↦ 1`, `101 ↦ 1`, `110 ↦ 1`, `111 ↦ 3`. -/
theorem fibre_three_zero : (fibre 3 [false, false, false]).length = 2 := by decide

theorem fibre_three_three : (fibre 3 [false, true, true]).length = 1 := by decide

theorem fibre_three_five : (fibre 3 [true, false, true]).length = 1 := by decide

theorem fibre_three_six : (fibre 3 [true, true, false]).length = 1 := by decide

theorem fibre_three_seven : (fibre 3 [true, true, true]).length = 3 := by decide

/-! ## 10. Uniform exact-image statements at widths one to three -/

/-- The exact width-one image. -/
def imageOne : List (List Bool) := [[false]]

/-- The exact width-two image. -/
def imageTwo : List (List Bool) := [[false, false], [true, true]]

theorem imageOne_nodup : imageOne.Nodup := by decide

theorem imageOne_length : imageOne.length = 1 := by decide

theorem imageOne_cover (row : List Bool) (h : row.length = 1) : stepRow row ∈ imageOne := by
  rw [stepRow_length_one row h]
  decide

theorem imageOne_attained (y : List Bool) (hy : y ∈ imageOne) : 0 < (fibre 1 y).length :=
  of_decide_eq_true
    ((List.all_eq_true.mp (by decide : imageOne.all (fun z => decide (0 < (fibre 1 z).length)) = true)) y hy)

theorem imageTwo_nodup : imageTwo.Nodup := by decide

theorem imageTwo_length : imageTwo.length = 2 := by decide

theorem imageTwo_cover (row : List Bool) (h : row.length = 2) : stepRow row ∈ imageTwo := by
  rcases stepRow_length_two row h with h' | h' <;> rw [h'] <;> decide

theorem imageTwo_attained (y : List Bool) (hy : y ∈ imageTwo) : 0 < (fibre 2 y).length :=
  of_decide_eq_true
    ((List.all_eq_true.mp (by decide : imageTwo.all (fun z => decide (0 < (fibre 2 z).length)) = true)) y hy)

theorem imageThree_cover (row : List Bool) (h : row.length = 3) : stepRow row ∈ imageThree :=
  stepRow_length_three row h

theorem imageThree_attained (y : List Bool) (hy : y ∈ imageThree) : 0 < (fibre 3 y).length :=
  of_decide_eq_true
    ((List.all_eq_true.mp (by decide : imageThree.all (fun z => decide (0 < (fibre 3 z).length)) = true)) y hy)

end Rule110SpecBridge
