import Spec

/-!
# Rule 110: the four-state cyclic predecessor automaton and the forbidden family `010^k10`

This module works directly against the locked specification `Spec.lean`
(`rule110`, `stepRow`) and proves, for **every positive width**, that no cyclic
row maps to a word of the form `0 1 0^k 1 0` with `k >= 1`.

* `PairState = Bool x Bool` is the pair-state set `Q = {00,01,10,11}`.
* `edge b q q'` is the intake transition relation: adjacent states `(a,b)` and
  `(b,c)` carry label `b'` exactly when `rule110 a b c = b'` (`q = (a,b)`,
  `q' = (b,c)`, `q'.2 = c`).
* `Path L q q'` is a labelled path of the automaton reading the word `L`.

The ordinary argument, formalised here once for all `k`, is:
reading `0` from any state lands in `{00,11}`; a following `1` lands in
`{01,10}`; a following `0` forces `00` (the only surviving state); further
zeros keep `00`; the next `1` forces `01`; and `01` has **no** outgoing `0`
edge.  Hence no path — closed or open — carries `0 1 0^k 1 0`.

Transport to the locked semantics is cellwise: on a cyclic row, consecutive
pair states `(x_(i-1), x_i)` are joined by an edge whose label is exactly
`stepRow x i`, so a forbidden word in the image would produce a forbidden
labelled path.  The argument never uses the diagonal closure hypothesis, so it
holds for the ring, for the infinite line, and for cyclic windows.
-/


/-!
# Part 1: edges, labelled paths, and the path-level theorem

Pair states `Q = Bool x Bool`; an edge `(a,b) --c--> (b,c)` is labelled by the
locked `Spec.rule110 a b c`.  Main results of this part: labelled paths, the
forced-state lemmas, and `no_path_010k10` — no labelled path (open or closed)
carries `0 1 0^k 1 0`.
-/

namespace Rule110Predecessor

/-- Pair states of the cyclic predecessor automaton. -/
abbrev PairState : Type := Bool × Bool

/-- `edge b q q'`: the pair state `q = (a,c)` moves to `q' = (c,d)` while the
locked cell rule emits `b`.  This is exactly one cell of `Spec.stepRow`:
the middle bit is `q.2`, the left bit `q.1`, the right bit `q'.2`. -/
def edge (b : Bool) (q q' : PairState) : Prop :=
  q'.1 = q.2 ∧ rule110 q.1 q.2 q'.2 = b

instance edgeDecidable (b : Bool) (q q' : PairState) : Decidable (edge b q q') := by
  unfold edge; infer_instance

/-- A labelled path: a finite sequence of automaton edges whose labels are
exactly the given word. -/
inductive Path : List Bool → PairState → PairState → Prop where
  /-- The empty path stays put. -/
  | nil (q : PairState) : Path [] q q
  /-- Prepend one labelled edge. -/
  | cons {b : Bool} {L : List Bool} {q q' q'' : PairState} :
      edge b q q' → Path L q' q'' → Path (b :: L) q q''

/-- Concatenation of labelled paths. -/
theorem Path.append {L₁ L₂ : List Bool} {q q' q'' : PairState}
    (h₁ : Path L₁ q q') (h₂ : Path L₂ q' q'') : Path (L₁ ++ L₂) q q'' := by
  induction h₁ with
  | nil q => exact h₂
  | cons e _ ih => exact Path.cons e (ih h₂)

/-- Append a single labelled edge at the end of a path. -/
theorem Path.append_singleton {L : List Bool} {q q' : PairState} {b : Bool} {q'' : PairState}
    (h : Path L q q') (he : edge b q' q'') : Path (L ++ [b]) q q'' :=
  h.append (Path.cons he (Path.nil q''))

/-! ## Forced state shapes -/

/-- Reading `0` from any pair state lands in `00` or `11`. -/
theorem edge_false_shape (q q' : PairState) (h : edge false q q') :
    q' = (false, false) ∨ q' = (true, true) := by
  rcases q with ⟨a, b⟩
  rcases q' with ⟨c, d⟩
  simp only [edge] at h
  cases a <;> cases b <;> cases d <;> simp_all [rule110]

/-- From `00`, the label `0` fixes the next state to be `00`. -/
theorem edge_false_zero_zero (q' : PairState) (h : edge false (false, false) q') :
    q' = (false, false) := by
  rcases q' with ⟨c, d⟩
  simp only [edge] at h
  cases d <;> simp_all [rule110]

/-- From `00`, the label `1` fixes the next state to be `01`. -/
theorem edge_true_zero_zero (q' : PairState) (h : edge true (false, false) q') :
    q' = (false, true) := by
  rcases q' with ⟨c, d⟩
  simp only [edge] at h
  cases d <;> simp_all [rule110]

/-- From `11`, the label `1` fixes the next state to be `10`. -/
theorem edge_true_one_one (q' : PairState) (h : edge true (true, true) q') :
    q' = (true, false) := by
  rcases q' with ⟨c, d⟩
  simp only [edge] at h
  cases d <;> simp_all [rule110]

/-- From `01` there is no edge labelled `0`: this is the dead end. -/
theorem edge_false_zero_one (q' : PairState) (h : edge false (false, true) q') : False := by
  rcases q' with ⟨c, d⟩
  simp only [edge] at h
  cases d <;> simp_all [rule110]

/-- From `10`, the label `0` fixes the next state to be `00`. -/
theorem edge_false_one_zero (q' : PairState) (h : edge false (true, false) q') :
    q' = (false, false) := by
  rcases q' with ⟨c, d⟩
  simp only [edge] at h
  cases d <;> simp_all [rule110]

/-! ## The word `010^k10` -/

/-- `word010 m` is `010^(m+1)10`. -/
def word010 (m : Nat) : List Bool :=
  false :: true :: false :: (List.replicate m false ++ [true, false])

theorem length_word010 (m : Nat) : (word010 m).length = m + 5 := by
  simp [word010]

/-- Once the automaton sits in `00`, no word `0^m 10` can be read. -/
theorem no_path_from_zero_zero :
    ∀ (m : Nat) (q : PairState),
      ¬ Path (List.replicate m false ++ [true, false]) (false, false) q
  | 0, q, h => by
      cases h with
      | cons e1 h1 =>
          cases h1 with
          | cons e2 _ =>
              rw [edge_true_zero_zero _ e1] at e2
              exact edge_false_zero_one _ e2
  | m + 1, q, h => by
      cases h with
      | cons e1 h1 =>
          rw [edge_false_zero_zero _ e1] at h1
          exact no_path_from_zero_zero m q h1

/-- **No labelled path carries `010^k10`** for any `k ≥ 1`: the prefix `010`
forces the pair state `00`, zeros keep it at `00`, the following `1` forces
`01`, where the final `0` has no outgoing edge. -/
theorem no_path_010k10 (m : Nat) (q q' : PairState) :
    ¬ Path (word010 m) q q' := by
  intro h
  cases h with
  | cons e1 h1 =>
      cases h1 with
      | cons e2 h2 =>
          cases h2 with
          | cons e3 h3 =>
              rcases edge_false_shape _ _ e1 with hq | hq
              · rw [hq] at e2
                rw [edge_true_zero_zero _ e2] at e3
                exact edge_false_zero_one _ e3
              · rw [hq] at e2
                rw [edge_true_one_one _ e2] at e3
                rw [edge_false_one_zero _ e3] at h3
                exact no_path_from_zero_zero m q' h3

/-- The five-cell word `01010` in the shape used by the existing
`Rule110GlobalDynamics.orphan01010`. -/
theorem word010_zero : word010 0 = [false, true, false, true, false] := rfl

end Rule110Predecessor


/-!
# Part 2: transport to the locked `Spec.stepRow`
-/

namespace Rule110Predecessor

/-! ## Unfolding the locked `Spec.stepRow` -/

@[simp] theorem length_stepRow (row : List Bool) : (stepRow row).length = row.length := by
  simp [stepRow]

/-- Cellwise reading of one official list update (same proof as
`Rule110SpecCausal.getD_stepRow`). -/
theorem getD_stepRow (row : List Bool) (i : Nat) :
    (stepRow row).getD i false =
      if i < row.length then
        rule110 (row.getD ((i + row.length - 1) % row.length) false)
                (row.getD i false) (row.getD ((i + 1) % row.length) false)
      else false := by
  by_cases h : i < row.length
  · rw [List.getD_eq_getElem?_getD]; simp [stepRow, h]
  · have hlen : (stepRow row).length ≤ i := by rw [length_stepRow]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none, if_neg h]

/-! ## The wrapped pair state of a cyclic row -/

/-- Left neighbour of site `i` on a row read cyclically with width `n`. -/
def leftBit (x : List Bool) (n i : Nat) : Bool :=
  x.getD ((i + n - 1) % n) false

/-- The pair state entering site `i` of a cyclic row. -/
def pairAt (x : List Bool) (n i : Nat) : PairState :=
  (leftBit x n i, x.getD (i % n) false)

theorem leftBit_succ (x : List Bool) (n i : Nat) (hn : 0 < n) :
    leftBit x n (i + 1) = x.getD (i % n) false := by
  unfold leftBit
  have h : i + 1 + n - 1 = i + n := by omega
  rw [h, Nat.add_mod_right]

theorem leftBit_mod (x : List Bool) (n i : Nat) (hn : 0 < n) :
    leftBit x n (i % n) = leftBit x n i := by
  unfold leftBit
  have h1 : i % n + n - 1 = i % n + (n - 1) := by omega
  have h2 : i + n - 1 = i + (n - 1) := by omega
  rw [h1, h2, Nat.mod_add_mod]

/-- One cell of the locked `stepRow` is exactly one automaton edge between the
wrapped pair states `(x_(i-1), x_i)` and `(x_i, x_(i+1))`. -/
theorem edge_stepRow (x : List Bool) (n i : Nat) (hlen : x.length = n) (hn : 0 < n) :
    edge ((stepRow x).getD (i % n) false) (pairAt x n i) (pairAt x n (i + 1)) := by
  have hlt : i % n < x.length := by
    rw [hlen]; exact Nat.mod_lt i hn
  refine ⟨?_, ?_⟩
  · show leftBit x n (i + 1) = x.getD (i % n) false
    exact leftBit_succ x n i hn
  · show rule110 (leftBit x n i) (x.getD (i % n) false) (x.getD ((i + 1) % n) false)
        = (stepRow x).getD (i % n) false
    rw [getD_stepRow, if_pos hlt, hlen, ← Nat.mod_add_mod i n 1, ← leftBit_mod x n i hn]
    simp only [leftBit]

/-- Reading `t` consecutive cells of a cyclic row gives a labelled path of the
pair automaton. -/
theorem path_range (x : List Bool) (n : Nat) (hlen : x.length = n) (hn : 0 < n) (i : Nat) :
    ∀ t : Nat, Path ((List.range t).map (fun j => (stepRow x).getD ((i + j) % n) false))
      (pairAt x n i) (pairAt x n (i + t)) := by
  intro t
  induction t with
  | zero => exact Path.nil _
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      exact ih.append_singleton (edge_stepRow x n (i + t) hlen hn)

/-- Recovering a list from its indexed `getD` readings. -/
theorem map_range_getD (L : List Bool) :
    (List.range L.length).map (fun j => L.getD j false) = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      rw [List.length_cons, List.range_succ_eq_map]
      simp only [List.map_cons, List.getD_cons_zero]
      have h : (List.map ((fun j => (a :: t).getD j false) ∘ Nat.succ) (List.range t.length))
             = (List.map (fun j => t.getD j false) (List.range t.length)) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]
      rw [List.map_map, h, ih]

/-! ## The forbidden family on the locked cyclic update -/

/-- **No cyclic row of any positive width maps to `0 1 0^k 1 0`** (`k = m+1 ≥ 1`),
under the locked `Spec.stepRow`. -/
theorem stepRow_ne_010k10 (m : Nat) (x : List Bool) : stepRow x ≠ word010 m := by
  intro h
  have hlen : x.length = m + 5 := by
    have hc := congrArg List.length h
    simpa [length_stepRow, length_word010] using hc
  have hstep : (stepRow x).length = m + 5 := by rw [length_stepRow, hlen]
  have hlabels : (List.range (m + 5)).map (fun j => (stepRow x).getD (j % (m + 5)) false)
      = word010 m := by
    have h1 : (List.range (m + 5)).map (fun j => (stepRow x).getD (j % (m + 5)) false)
        = (List.range (m + 5)).map (fun j => (stepRow x).getD j false) := by
      apply List.map_congr_left
      intro j hj
      have hj' : j < m + 5 := by simpa using hj
      rw [Nat.mod_eq_of_lt hj']
    rw [h1, ← hstep, map_range_getD]
    exact h
  have hpath := path_range x (m + 5) hlen (by omega) 0 (m + 5)
  simp only [Nat.zero_add] at hpath
  rw [hlabels] at hpath
  exact no_path_010k10 m _ _ hpath

end Rule110Predecessor


/-!
# Part 3: consequences, the infinite line, and compiled controls
-/

namespace Rule110Predecessor

/-! ## The cyclic window form (strictly stronger than the whole-row form) -/

/-- **No cyclic window of the locked update is `0 1 0^k 1 0`** (`k = m+1 ≥ 1`),
at any site of any width at least `m+5`. -/
theorem stepRow_window_ne_010k10 (m : Nat) (x : List Bool) (i : Nat)
    (hwin : m + 5 ≤ x.length) :
    (List.range (m + 5)).map (fun j => (stepRow x).getD ((i + j) % x.length) false)
      ≠ word010 m := by
  intro h
  have hn : 0 < x.length := by omega
  have hp := path_range x x.length rfl hn i (m + 5)
  rw [h] at hp
  exact no_path_010k10 m _ _ hp

/-! ## The infinite line (local windows) -/

/-- Consecutive cells of an arbitrary one-sided infinite row give a labelled path. -/
theorem path_of_window (f : Nat → Bool) (t : Nat) :
    Path ((List.range t).map (fun j => rule110 (f j) (f (j + 1)) (f (j + 2))))
      (f 0, f 1) (f t, f (t + 1)) := by
  induction t with
  | zero => exact Path.nil _
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      have he : edge (rule110 (f t) (f (t + 1)) (f (t + 2))) (f t, f (t + 1))
          (f (t + 1), f (t + 2)) := ⟨rfl, rfl⟩
      exact ih.append_singleton he

/-- **No window of any Rule 110 trajectory on the infinite line is `0 1 0^k 1 0`**,
for every `k ≥ 1` and every starting site. -/
theorem no_window_010k10 (m : Nat) (f : Nat → Bool) :
    (List.range (m + 5)).map (fun j => rule110 (f j) (f (j + 1)) (f (j + 2)))
      ≠ word010 m := by
  intro h
  have hp := path_of_window f (m + 5)
  rw [h] at hp
  exact no_path_010k10 m _ _ hp

/-! ## The existing five-cell orphan `01010` -/

/-- `01010` is forbidden on the infinite line: the same statement as
`Rule110GlobalDynamics.no_local_orphan_01010`, obtained here from the automaton
argument instead of a `2^7` case split. -/
theorem no_local_orphan_01010 (a b c d e f g : Bool) :
    [rule110 a b c, rule110 b c d, rule110 c d e, rule110 d e f, rule110 e f g]
      ≠ [false, true, false, true, false] := by
  have h := no_window_010k10 0 (fun j => [a, b, c, d, e, f, g].getD j false)
  simpa [word010, List.range_succ] using h

/-- `01010` is forbidden as a whole cyclic row of width five. -/
theorem stepRow_ne_01010 (x : List Bool) : stepRow x ≠ [false, true, false, true, false] := by
  have h := stepRow_ne_010k10 0 x
  simpa [word010] using h

/-- `01010` is forbidden in every cyclic window of every row of width at least five. -/
theorem stepRow_window_ne_01010 (x : List Bool) (i : Nat) (hwin : 5 ≤ x.length) :
    (List.range 5).map (fun j => (stepRow x).getD ((i + j) % x.length) false)
      ≠ [false, true, false, true, false] := by
  have h := stepRow_window_ne_010k10 0 x i (by simpa using hwin)
  simpa [word010] using h

/-! ## The official locked width 256 -/

/-- The word of the width-256 instance of the forbidden family: `0 1 0^252 1 0`. -/
theorem length_word010_251 : (word010 251).length = 256 := by simp [length_word010]

/-- At the locked width `256` the word `0 1 0^252 1 0` is not in the image. -/
theorem stepRow_256_ne_010k10 (x : List Bool) (_hlen : x.length = 256) :
    stepRow x ≠ word010 251 :=
  stepRow_ne_010k10 251 x

/-! ## Compiled finite controls

These are finite checks only; the theorems above are the universal statements.
-/

/-- All pair states in the intake order `(00, 01, 10, 11)`. -/
def allStates : List PairState :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- Row `k` of `0,1` words of width `n`, bit `i` of `k` in cell `i`. -/
def rowsOfLength (n : Nat) : List (List Bool) :=
  (List.range (2 ^ n)).map fun k => (List.range n).map fun i => (k / 2 ^ i) % 2 == 1

/-- Number of distinct rows of width `n` that occur as `stepRow` outputs. -/
def imageSize (n : Nat) : Nat :=
  ((rowsOfLength n).filter fun y => (rowsOfLength n).any fun x => stepRow x == y).length

/-- The intake's label-`b` transition mask: bit `4*i+j` is set iff
`allStates[i]` has a `b`-labelled edge to `allStates[j]`. -/
def mask (b : Bool) : Nat :=
  (List.range 16).foldl
    (fun acc k => acc + (if edge b (allStates.getD (k / 4) (false, false))
        (allStates.getD (k % 4) (false, false)) then 2 ^ k else 0)) 0

/-- The intake mask `T0 = 0x8101`. -/
theorem mask_false : mask false = 0x8101 := by decide

/-- The intake mask `T1 = 0x42c2`. -/
theorem mask_true : mask true = 0x42c2 := by decide

/-- Width one: the word `0` has exactly two closed 1-step paths (`00` and `11`),
matching its two actual cyclic predecessors. -/
theorem width1_closed_zero : (allStates.filter fun q => edge false q q).length = 2 := by decide

/-- Width one: the word `1` has no closed 1-step path, matching its empty fibre. -/
theorem width1_closed_one : (allStates.filter fun q => edge true q q).length = 0 := by decide

/-- Width one: `0` has two distinct actual predecessors, `00…` and `11…`. -/
theorem width1_predecessors_zero :
    stepRow [false] = [false] ∧ stepRow [true] = [false] ∧ ([false] : List Bool) ≠ [true] := by
  decide

/-- Width one: two distinct rows, equal images. -/
theorem width1_two_predecessors : stepRow [false] = stepRow [true] ∧ ¬ ([false] : List Bool) = [true] := by
  decide

/-- Width one: the global update is not injective. -/
theorem width1_not_injective :
    ¬ Function.Injective (fun r : {r : List Bool // r.length = 1} => stepRow r) := by
  intro hinj
  have h1 : stepRow [false] = stepRow [true] := by decide
  have h2 : (⟨[false], rfl⟩ : {r : List Bool // r.length = 1}) = ⟨[true], rfl⟩ :=
    hinj (by simpa using h1)
  exact absurd (congrArg Subtype.val h2) (by decide)

/-- Width one: only `0` is in the image. -/
theorem width1_image : imageSize 1 = 1 := by decide

/-- Width two: the image has exactly two rows. -/
theorem width2_image : imageSize 2 = 2 := by decide

/-- Width three: five rows, matching the intake control. -/
theorem width3_image : imageSize 3 = 5 := by decide

/-- Width five: `22` rows, matching the intake control `1,2,5,10,22`. -/
theorem width5_image : imageSize 5 = 22 := by decide

/-- No row of width five maps to `01010`: finite control for the universal theorem. -/
theorem width5_no_01010 :
    (rowsOfLength 5).all (fun x => !(stepRow x == [false, true, false, true, false])) = true := by
  decide

/-- No row of width seven maps to `0100010` (`k = 3`, `word010 2`): finite control. -/
theorem width7_no_0100010 : (rowsOfLength 7).all (fun x => !(stepRow x == word010 2)) = true := by
  decide

/-- The width-five control in quantified form. -/
theorem width5_no_01010' :
    ∀ x ∈ rowsOfLength 5, stepRow x ≠ [false, true, false, true, false] := by
  have h := width5_no_01010
  rw [List.all_eq_true] at h
  intro x hx hxy
  have h2 := h x hx
  rw [hxy] at h2
  simp at h2

/-! ## Positive time and the locked width 256 -/

/-- Iteration preserves the row length. -/
theorem iterRow_length (t : Nat) (row : List Bool) : (iterRow t row).length = row.length := by
  induction t generalizing row with
  | zero => rfl
  | succ t ih => rw [iterRow, ih, length_stepRow]

/-- The width-256 window form of the forbidden family: on the locked width, the
word `0 1 0^252 1 0` occurs in no cyclic window of any row. -/
theorem stepRow_window_256_ne_010k10 (x : List Bool) (hlen : x.length = 256) (i : Nat) :
    (List.range 256).map (fun j => (stepRow x).getD ((i + j) % 256) false)
      ≠ word010 251 := by
  have h := stepRow_window_ne_010k10 251 x i (by omega)
  rwa [hlen] at h

/-- One more update is one more `stepRow` on the left. -/
theorem iterRow_stepRow (t : Nat) (row : List Bool) :
    iterRow t (stepRow row) = stepRow (iterRow t row) := by
  induction t generalizing row with
  | zero => rfl
  | succ t ih =>
      show iterRow t (stepRow (stepRow row)) = stepRow (iterRow t (stepRow row))
      exact ih (stepRow row)

/-- **Positive time**: after at least one locked update, no cyclic window of any
row contains `0 1 0^k 1 0` (`k = m+1 >= 1`). -/
theorem iterRow_window_ne_010k10 (m : Nat) (t : Nat) (ht : 0 < t) (row : List Bool) (i : Nat)
    (hwin : m + 5 ≤ row.length) :
    (List.range (m + 5)).map (fun j => (iterRow t row).getD ((i + j) % row.length) false)
      ≠ word010 m := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hstep : iterRow q.succ row = stepRow (iterRow q row) := iterRow_stepRow q row
  have hl : (iterRow q row).length = row.length := iterRow_length q row
  rw [hstep, ← hl]
  exact stepRow_window_ne_010k10 m (iterRow q row) i (by rw [hl]; exact hwin)

/-- Width four: ten rows, continuing the intake control `1,2,5,10,22`. -/
theorem width4_image : imageSize 4 = 10 := by decide

/-- Width six: `41` rows (independent Python enumeration agrees). -/
theorem width6_image : imageSize 6 = 41 := by decide

/-- Width two: the row `00` has two predecessors. -/
theorem width2_fibre_zero :
    ((rowsOfLength 2).filter fun x => stepRow x == [false, false]).length = 2 := by decide

/-- Width two: the row `11` has two predecessors. -/
theorem width2_fibre_one :
    ((rowsOfLength 2).filter fun x => stepRow x == [true, true]).length = 2 := by decide

/-- Non-vacuity: the automaton does have paths (`00` has a `0`-self-loop), so the
forbidden-word theorem is a real restriction and not an empty statement. -/
theorem path_nontrivial : Path [false] (false, false) (false, false) :=
  Path.cons ⟨rfl, rfl⟩ (Path.nil _)

end Rule110Predecessor
