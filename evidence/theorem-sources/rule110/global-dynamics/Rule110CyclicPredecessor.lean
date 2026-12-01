import Spec

/-!
# Rule 110: exact four-state cyclic predecessor automaton

Core Lean 4.33.1 development (no Mathlib).  Contents:

* `csucc`/`cpred`: the cyclic index shifts, definitionally equal to the index
  arithmetic `(i + n - 1) % n` / `(i + 1) % n` used by the locked `Spec.stepRow`.
* `cycStep`: `Spec.stepRow` on `Fin n → Bool`; `stepRow_ofFn` proves the two
  agree on every row (all widths).
* `Q = Bool × Bool`, `edge`, `T b`, `matMul`, `matProd`, `traceNat`: the
  four-state predecessor automaton over the natural-number semiring, with
  `T_mask_false : encMat (T false) = 0x8101` and
  `T_mask_true : encMat (T true) = 0x42c2` (SPROUT row-major masks).
* `seg`: the multiplicity-weighted labelled-path recursion; `seg_eq_matProd`
  proves the matrix product entry is that path count (Nat semiring, not Bool
  support and not F2 parity), hence `traceNat_eq_closed`.
* `ClosedPath`: a closed labelled path of pair states; 
  `exists_stepRow_iff_closedPath` proves, for every width `n`, that a row is in
  the image of one locked `Spec.stepRow` step iff it admits a closed labelled
  path (diagonal closure, not an open path).
* Width-one/width-two controls: two distinct width-one predecessors of `0`,
  non-injectivity, and `traceNat = stepRow` fibre cardinality at widths 1 and 2.
-/

namespace R110


/-! ## Cyclic index shift on `Fin n` (matches `Spec.stepRow`'s `%` indices) -/

/-- Cyclic successor on `Fin n`. -/
def csucc {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- Cyclic predecessor on `Fin n`; the index used by `Spec.stepRow` is
`(i + n - 1) % n`. -/
def cpred {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem cpred_val {n : Nat} (i : Fin n) :
    (cpred i).val = (i.val + n - 1) % n := rfl

theorem csucc_val {n : Nat} (i : Fin n) :
    (csucc i).val = (i.val + 1) % n := rfl

/-- `(a + n) % n = a % n`, in the shape needed below. -/
theorem add_n_mod (a n : Nat) : (a + n) % n = a % n := by
  have h : a + n = a + 1 * n := by omega
  rw [h, Nat.add_mul_mod_self_right]

theorem csucc_cpred {n : Nat} (i : Fin n) : csucc (cpred i) = i := by
  have hn : 0 < n := by have := i.isLt; omega
  apply Fin.ext
  rw [csucc_val, cpred_val]
  by_cases h : i.val = 0
  · rw [h]
    have : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  · have hlt : i.val - 1 < n := by omega
    have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [h1, add_n_mod, Nat.mod_eq_of_lt hlt]
    have : i.val - 1 + 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt i.isLt]

theorem cpred_csucc {n : Nat} (i : Fin n) : cpred (csucc i) = i := by
  have hn : 0 < n := by have := i.isLt; omega
  apply Fin.ext
  rw [cpred_val, csucc_val]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, add_n_mod, Nat.mod_eq_of_lt i.isLt]
  · have h2 : i.val + 1 = n := by omega
    rw [h2, Nat.mod_self, Nat.zero_add]
    have : n - 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt i.isLt]

/-- The cyclic Rule 110 update on `Fin n → Bool`. -/
def cycStep {n : Nat} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => rule110 (x (cpred i)) (x i) (x (csucc i))

/-! ## The four pair states -/

/-- Pair state `(a,b)` of adjacent cells. -/
abbrev Q := Bool × Bool

/-- `Q` enumerated. -/
def qall : List Q := [(false, false), (false, true), (true, false), (true, true)]

/-- Explicit four-term sum over `Q` (replaces `Finset.univ.sum`). -/
def qsum (f : Q → Nat) : Nat :=
  f (false, false) + f (false, true) + f (true, false) + f (true, true)

/-- The labelled transition relation: `(a,b) → (b,c)` carries label `b'` iff
`rule110 a b c = b'`. -/
def edge (b' : Bool) (q v : Q) : Prop := v.1 = q.2 ∧ rule110 q.1 q.2 v.2 = b'

instance (b' : Bool) (q v : Q) : Decidable (edge b' q v) := by
  unfold edge; infer_instance

/-- The `Nat`-valued (multiplicity) transfer matrix for output bit `b`. -/
def T (b : Bool) : Q → Q → Nat := fun q v => if edge b q v then 1 else 0

/-- Matrix multiplication over `Nat`. -/
def matMul (A B : Q → Q → Nat) : Q → Q → Nat := fun q v => qsum (fun w => A q w * B w v)

/-- Identity matrix. -/
def matOne : Q → Q → Nat := fun q v => if q = v then 1 else 0

/-- Product of the transfer matrices along a word. -/
def matProd (L : List Bool) : Q → Q → Nat :=
  L.foldr (fun b acc => matMul (T b) acc) matOne

/-- The `Nat` trace of the transfer product: "closed paths counted with
multiplicity". -/
def traceNat (L : List Bool) : Nat := qsum (fun q => matProd L q q)

/-! ## The path recursion (deliberate multiplicity count)

`seg L q v` counts the bit strings `c₁ … cₙ` such that reading `L` from state
`q` walks the labelled automaton to state `v`. -/

/-- Left-recursive multiplicity count of paths labelled by `L` from `q` to `v`. -/
def seg : List Bool → Q → Q → Nat
  | [], q, v => if q = v then 1 else 0
  | b :: L, q, v =>
      (if rule110 q.1 q.2 false = b then seg L (q.2, false) v else 0) +
      (if rule110 q.1 q.2 true = b then seg L (q.2, true) v else 0)

/-- Two-step unfolding of the transfer matrix entry, matching `seg`. -/
theorem qsum_T_mul (b : Bool) (q v : Q) (M : Q → Q → Nat) :
    qsum (fun w => T b q w * M w v) =
      (if rule110 q.1 q.2 false = b then M (q.2, false) v else 0) +
      (if rule110 q.1 q.2 true = b then M (q.2, true) v else 0) := by
  obtain ⟨a, c⟩ := q
  cases c
  · by_cases h1 : rule110 a false false = b <;> by_cases h2 : rule110 a false true = b <;>
      simp [qsum, T, edge, h1, h2]
  · by_cases h1 : rule110 a true false = b <;> by_cases h2 : rule110 a true true = b <;>
      simp [qsum, T, edge, h1, h2]

/-- **The Nat-semiring trace of the path recursion**: the matrix product entry
equals the multiplicity of labelled paths. -/
theorem seg_eq_matProd (L : List Bool) (q v : Q) : seg L q v = matProd L q v := by
  induction L generalizing q with
  | nil => simp [seg, matProd, matOne]
  | cons b L ih =>
      rw [seg, ih]
      show _ = matMul (T b) (matProd L) q v
      rw [matMul, qsum_T_mul]
      congr 1 <;> rw [ih]

/-- The `Nat` trace is the total multiplicity of closed labelled paths. -/
theorem traceNat_eq_closed (L : List Bool) : traceNat L = qsum (fun q => seg L q q) := by
  simp only [traceNat, seg_eq_matProd]



/-! ## Bridge from `Spec.stepRow` on `List Bool` to `cycStep` on `Fin n → Bool` -/

theorem getD_ofFn {n : Nat} (x : Fin n → Bool) {k : Nat} (h : k < n) :
    (List.ofFn x).getD k false = x ⟨k, h⟩ := by
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rwa [List.length_ofFn])]
  rw [List.getElem_ofFn]
  rfl

/-- `List.ofFn` is injective. -/
theorem ofFn_inj {n : Nat} {x y : Fin n → Bool} (h : List.ofFn x = List.ofFn y) : x = y := by
  funext i
  have hx : (List.ofFn x).getD i.val false = x i := getD_ofFn x i.isLt
  have hy : (List.ofFn y).getD i.val false = y i := getD_ofFn y i.isLt
  rw [← hx, h, hy]

/-- **Spec bridge**: one official cyclic `Spec.stepRow` step on a `List Bool`
row is the pair-automaton one-step map on `Fin n → Bool`. -/
theorem stepRow_ofFn {n : Nat} (x : Fin n → Bool) :
    stepRow (List.ofFn x) = List.ofFn (cycStep x) := by
  apply List.ext_getElem
  · simp [stepRow]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    have hi' : i < n := by rw [List.length_ofFn] at h2; exact h2
    simp only [stepRow, cycStep, List.getElem_map, List.getElem_range, List.length_ofFn]
    rw [getD_ofFn x (Nat.mod_lt _ (by omega)), getD_ofFn x hi',
      getD_ofFn x (Nat.mod_lt _ (by omega))]
    rfl

/-! ## Closed labelled paths of the four pair states -/

/-- A closed labelled path of pair states: `s i = (x_i, x_{i+1})` with
`(s i) → (s (i+1))` carrying label `y i`, cyclically. -/
def ClosedPath {n : Nat} (y : Fin n → Bool) : Prop :=
  ∃ s : Fin n → Q,
    (∀ i, (s i).2 = (s (csucc i)).1) ∧
    (∀ i, rule110 (s i).1 (s i).2 (s (csucc i)).2 = y i)

/-- **Cyclic predecessor existence is exactly closed-path existence**, for every
width `n` (no positivity hypothesis is needed; `Fin 0` is vacuous). -/
theorem exists_cycStep_iff_closedPath {n : Nat} (y : Fin n → Bool) :
    (∃ x : Fin n → Bool, cycStep x = y) ↔ ClosedPath y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i => (x (cpred i), x i), fun i => by simp [cpred_csucc], fun i => rfl⟩
  · rintro ⟨s, hmatch, hlab⟩
    refine ⟨fun i => (s i).2, ?_⟩
    funext i
    show rule110 ((s (cpred i)).2) ((s i).2) ((s (csucc i)).2) = y i
    rw [hmatch (cpred i), csucc_cpred i]
    exact hlab i

/-- **In official coordinates**: `List.ofFn y` is the image of one locked
`Spec.stepRow` step iff its pair-state row admits a closed labelled path. -/
theorem exists_stepRow_iff_closedPath {n : Nat} (y : Fin n → Bool) :
    (∃ x : Fin n → Bool, stepRow (List.ofFn x) = List.ofFn y) ↔ ClosedPath y := by
  rw [← exists_cycStep_iff_closedPath]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, ofFn_inj (by rw [← stepRow_ofFn]; exact hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by rw [stepRow_ofFn]⟩



/-! ## Concrete mask check: the SPROUT matrices `T0 = 0x8101`, `T1 = 0x42c2` -/

/-- Row-major 16-bit encoding of a `Q → Q → Nat` matrix: the low nibble is the
row of state `00`, and inside a row bit `2*b+c` is column `(b,c)`. -/
def encRow (A : Q → Q → Nat) (q : Q) : Nat :=
  A q (false, false) + 2 * A q (false, true) + 4 * A q (true, false) + 8 * A q (true, true)

def encMat (A : Q → Q → Nat) : Nat :=
  encRow A (false, false) + 16 * encRow A (false, true) +
  256 * encRow A (true, false) + 4096 * encRow A (true, true)

/-- `T0 = 0x8101`, the SPROUT row-major mask, for the `Nat` transfer matrix. -/
theorem T_mask_false : encMat (T false) = 0x8101 := by decide

/-- `T1 = 0x42c2`, the SPROUT row-major mask, for the `Nat` transfer matrix. -/
theorem T_mask_true : encMat (T true) = 0x42c2 := by decide

/-! ## Width one and width two controls against the locked `Spec.stepRow` -/

/-- The two rows of width one. -/
def rows1 : List (Fin 1 → Bool) := [fun _ => false, fun _ => true]

/-- The four rows of width two, in the order `00, 01, 10, 11`. -/
def rows2 : List (Fin 2 → Bool) :=
  [fun _ => false,
   fun i => decide (i.val = 1),
   fun i => decide (i.val = 0),
   fun _ => true]

/-- Fibre cardinality over an explicit row enumeration (finite control only). -/
def fibList {n : Nat} (rows : List (Fin n → Bool)) (y : Fin n → Bool) : Nat :=
  (rows.filter (fun x => stepRow (List.ofFn x) = List.ofFn y)).length

theorem ofFn1_false : List.ofFn (fun _ : Fin 1 => false) = [false] := by decide

theorem ofFn1_true : List.ofFn (fun _ : Fin 1 => true) = [true] := by decide

/-- Width one, output `0`: the all-`0` and the all-`1` rows both map to `0`. -/
theorem width1_00 : stepRow (List.ofFn (fun _ : Fin 1 => false)) = [false] := by decide

theorem width1_11 : stepRow (List.ofFn (fun _ : Fin 1 => true)) = [false] := by decide

/-- In width one, output `0` has **two distinct** predecessors. -/
theorem width1_two_predecessors :
    (fun _ : Fin 1 => (false : Bool)) ≠ (fun _ : Fin 1 => true) := by
  intro h
  have h2 : (false : Bool) = true := congrFun h 0
  exact Bool.noConfusion h2

/-- **Width-one update is not injective**, so the global map is not bijective. -/
theorem width1_not_injective :
    ¬ ∀ x y : Fin 1 → Bool, stepRow (List.ofFn x) = stepRow (List.ofFn y) → x = y := by
  intro h
  exact width1_two_predecessors (h _ _ (by rw [width1_00, width1_11]))

/-- Width one keeps the whole fibre of `0`: `traceNat [0] = 2`. -/
theorem width1_trace_false : traceNat [false] = 2 := by decide

/-- Width one output `1` has empty fibre: `traceNat [1] = 0`. -/
theorem width1_trace_true : traceNat [true] = 0 := by decide

theorem width1_fibre_false : fibList rows1 (fun _ => false) = 2 := by decide

theorem width1_fibre_true : fibList rows1 (fun _ => true) = 0 := by decide

/-- Every width-one row is one of the two constants. -/
theorem fun1_cases (y : Fin 1 → Bool) :
    y = (fun _ => false) ∨ y = (fun _ => true) := by
  have h0 : ∀ i : Fin 1, i = 0 := fun i => Fin.ext (by omega)
  cases h : y 0
  · left; funext i; rw [h0 i]; exact h
  · right; funext i; rw [h0 i]; exact h

/-- **Width one: the natural trace equals the actual `stepRow` fibre
cardinality, for both output rows.** -/
theorem width1_trace_eq_fibre (y : Fin 1 → Bool) :
    traceNat (List.ofFn y) = fibList rows1 y := by
  rcases fun1_cases y with rfl | rfl
  · rw [ofFn1_false, width1_trace_false, width1_fibre_false]
  · rw [ofFn1_true, width1_trace_true, width1_fibre_true]

/-- Width two values of the natural trace, exhaustively. -/
theorem width2_trace_values :
    traceNat [false, false] = 2 ∧ traceNat [false, true] = 0 ∧
    traceNat [true, false] = 0 ∧ traceNat [true, true] = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **Width two: the natural trace equals the actual `stepRow` fibre
cardinality, for all four output rows.** -/
theorem width2_trace_eq_fibre :
    traceNat [false, false] = fibList rows2 (fun _ => false) ∧
    traceNat [false, true] = fibList rows2 (fun i : Fin 2 => decide (i.val = 1)) ∧
    traceNat [true, false] = fibList rows2 (fun i : Fin 2 => decide (i.val = 0)) ∧
    traceNat [true, true] = fibList rows2 (fun _ => true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Width two total: `4` predecessors spread over the fibre weights. -/
theorem width2_total :
    traceNat [false, false] + traceNat [false, true] +
    traceNat [true, false] + traceNat [true, true] = 4 := by decide

/-- Width one total: `2` predecessors, `2^1`. -/
theorem width1_total : traceNat [false] + traceNat [true] = 2 := by decide


/-! ## Support of the natural trace is closed-path existence (all widths)

`PathEx L q v` is the propositional labelled-path relation for the word `L`.
`seg_pos` shows the multiplicity count is positive exactly on it, so the
natural trace detects closed labelled paths without collapsing to support or to
`F2` parity: it keeps the multiplicities proved at width one and two below.
-/

/-- Propositional labelled path existence for the word `L` from `q` to `v`. -/
def PathEx : List Bool → Q → Q → Prop
  | [], q, v => q = v
  | b :: L, q, v =>
      (rule110 q.1 q.2 false = b ∧ PathEx L (q.2, false) v) ∨
      (rule110 q.1 q.2 true = b ∧ PathEx L (q.2, true) v)

/-- The multiplicity count is positive exactly on labelled paths. -/
theorem seg_pos {L : List Bool} {q v : Q} : 0 < seg L q v ↔ PathEx L q v := by
  induction L generalizing q with
  | nil =>
      rw [seg, PathEx]
      by_cases h : q = v <;> simp [h]
  | cons b L ih =>
      rw [seg, PathEx]
      have hsplit :
          0 < (if rule110 q.1 q.2 false = b then seg L (q.2, false) v else 0) +
              (if rule110 q.1 q.2 true = b then seg L (q.2, true) v else 0) ↔
            (0 < (if rule110 q.1 q.2 false = b then seg L (q.2, false) v else 0)) ∨
            (0 < (if rule110 q.1 q.2 true = b then seg L (q.2, true) v else 0)) := by omega
      rw [hsplit]
      by_cases c1 : rule110 q.1 q.2 false = b <;>
        by_cases c2 : rule110 q.1 q.2 true = b <;> simp [c1, c2, ih]

/-- **The natural trace is positive iff a closed labelled path exists**, for
every width. -/
theorem traceNat_pos_iff (L : List Bool) :
    0 < traceNat L ↔ ∃ q : Q, PathEx L q q := by
  rw [traceNat_eq_closed]
  simp only [qsum]
  constructor
  · intro h
    have hd : 0 < seg L (false, false) (false, false) ∨
        0 < seg L (false, true) (false, true) ∨
        0 < seg L (true, false) (true, false) ∨
        0 < seg L (true, true) (true, true) := by omega
    rcases hd with h1 | h1 | h1 | h1
    · exact ⟨(false, false), seg_pos.mp h1⟩
    · exact ⟨(false, true), seg_pos.mp h1⟩
    · exact ⟨(true, false), seg_pos.mp h1⟩
    · exact ⟨(true, true), seg_pos.mp h1⟩
  · rintro ⟨⟨a, b⟩, hq⟩
    have hp := seg_pos.mpr hq
    cases a <;> cases b <;> simp_all <;> omega

#print axioms seg_pos
#print axioms traceNat_pos_iff

/-! ## Axiom audit -/

#print axioms stepRow_ofFn
#print axioms seg_eq_matProd
#print axioms traceNat_eq_closed
#print axioms exists_cycStep_iff_closedPath
#print axioms exists_stepRow_iff_closedPath
#print axioms T_mask_false
#print axioms T_mask_true
#print axioms width1_not_injective
#print axioms width1_trace_eq_fibre
#print axioms width2_trace_eq_fibre

end R110
