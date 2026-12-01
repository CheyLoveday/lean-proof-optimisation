import Spec
import Rule110SpecBridge
import Rule110CyclicPredecessor

/-!
# Rule 110: the universal Nat-multiplicity predecessor count
-/

namespace R110

/-- A default pair state, used as the `getD` fallback throughout. -/
def dQ : Q := (false, false)

/-! ## Arithmetic of the cyclic index -/

theorem add_n_mod' (x n : Nat) : (x + n) % n = x % n := Nat.add_mod_right x n

/-- `(i + n - 1) % n = i - 1` for `1 ≤ i ≤ n`. -/
theorem pred_mod {i n : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) : (i + n - 1) % n = i - 1 := by
  have h : i + n - 1 = (i - 1) + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `(0 + n - 1) % n = n - 1` for `0 < n`. -/
theorem zero_pred_mod {n : Nat} (hn : 0 < n) : (0 + n - 1) % n = n - 1 := by
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- `(n + n - 1) % n = n - 1` for `0 < n`. -/
theorem double_pred_mod {n : Nat} (hn : 0 < n) : (n + n - 1) % n = n - 1 := by
  have h : n + n - 1 = (n - 1) + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## The state-sequence enumeration of labelled walks -/

/-- All state sequences `q = w0 -> w1 -> ... -> w_n = v` of the four-state
automaton reading the word `l` (length `n`). -/
def svals : List Bool → Q → Q → List (List Q)
  | [], q, v => if q = v then [[q]] else []
  | b :: l, q, v =>
      (if rule110 q.1 q.2 false = b then (svals l (q.2, false) v).map (fun w => q :: w)
        else []) ++
      (if rule110 q.1 q.2 true = b then (svals l (q.2, true) v).map (fun w => q :: w)
        else [])

/-- `svals` counts exactly what the multiplicity recursion `seg` counts. -/
theorem svals_length_eq_seg : ∀ (l : List Bool) (q v : Q), (svals l q v).length = seg l q v
  | [], q, v => by
      by_cases h : q = v <;> simp [svals, seg, h]
  | b :: l, q, v => by
      have ih := fun (q' v' : Q) => svals_length_eq_seg l q' v'
      simp only [svals, seg]
      by_cases c0 : rule110 q.1 q.2 false = b <;>
        by_cases c1 : rule110 q.1 q.2 true = b <;>
        simp [c0, c1, ih]

/-- Prepending one state to a walk witness. -/
theorem svals_facts_step (b d : Bool) (l : List Bool) (q v : Q) (w' : List Q)
    (hcd : rule110 q.1 q.2 d = b) (h1 : w'.length = l.length + 1)
    (h2 : w'.getD 0 dQ = (q.2, d)) (h3 : w'.getD l.length dQ = v)
    (h4 : ∀ j, j < l.length → (w'.getD j dQ).2 = (w'.getD (j + 1) dQ).1)
    (h5 : ∀ j, j < l.length →
      rule110 (w'.getD j dQ).1 (w'.getD j dQ).2 (w'.getD (j + 1) dQ).2 = l.getD j false) :
    (q :: w').length = (b :: l).length + 1 ∧ (q :: w').getD 0 dQ = q ∧
    (q :: w').getD (b :: l).length dQ = v ∧
    (∀ j, j < (b :: l).length → ((q :: w').getD j dQ).2 = ((q :: w').getD (j + 1) dQ).1) ∧
    (∀ j, j < (b :: l).length →
      rule110 ((q :: w').getD j dQ).1 ((q :: w').getD j dQ).2
        ((q :: w').getD (j + 1) dQ).2 = (b :: l).getD j false) := by
  have hlen : (q :: w').length = (b :: l).length + 1 := by simp [h1]
  have hlast : (q :: w').getD (b :: l).length dQ = v := by
    rw [List.length_cons, List.getD_cons_succ]
    exact h3
  have hcons : ∀ j, j < (b :: l).length →
      ((q :: w').getD j dQ).2 = ((q :: w').getD (j + 1) dQ).1 := by
    intro j hj
    cases j with
    | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [h2]
    | succ k =>
        have hk : k < l.length := by simpa using hj
        simp only [List.getD_cons_succ]
        exact h4 k hk
  have hlab : ∀ j, j < (b :: l).length →
      rule110 ((q :: w').getD j dQ).1 ((q :: w').getD j dQ).2
        ((q :: w').getD (j + 1) dQ).2 = (b :: l).getD j false := by
    intro j hj
    cases j with
    | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [h2, hcd]
    | succ k =>
        have hk : k < l.length := by simpa using hj
        simp only [List.getD_cons_succ]
        exact h5 k hk
  exact ⟨hlen, List.getD_cons_zero, hlast, hcons, hlab⟩

/-- **Recursion-free characterisation, forward direction.** -/
theorem svals_facts : ∀ (l : List Bool) (q v : Q) (w : List Q), w ∈ svals l q v →
    w.length = l.length + 1 ∧ w.getD 0 dQ = q ∧ w.getD l.length dQ = v ∧
    (∀ j, j < l.length → (w.getD j dQ).2 = (w.getD (j + 1) dQ).1) ∧
    (∀ j, j < l.length →
      rule110 (w.getD j dQ).1 (w.getD j dQ).2 (w.getD (j + 1) dQ).2 = l.getD j false)
  | [], q, v, w, h => by
      by_cases hqv : q = v
      · simp only [svals, if_pos hqv, List.mem_singleton] at h
        subst h
        exact ⟨by simp, by simp, by simp [hqv], by simp, by simp⟩
      · simp only [svals, if_neg hqv, List.not_mem_nil] at h
  | b :: l, q, v, w, h => by
      have ih := fun (q' v' : Q) (w' : List Q) (hw : w' ∈ svals l q' v') =>
        svals_facts l q' v' w' hw
      have key := fun (d : Bool) (c : rule110 q.1 q.2 d = b) (w' : List Q)
          (hw' : w' ∈ svals l (q.2, d) v) => svals_facts_step b d l q v w' c
            (ih _ _ _ hw').1 (ih _ _ _ hw').2.1 (ih _ _ _ hw').2.2.1
            (ih _ _ _ hw').2.2.2.1 (ih _ _ _ hw').2.2.2.2
      by_cases c0 : rule110 q.1 q.2 false = b
      · by_cases c1 : rule110 q.1 q.2 true = b
        · simp only [svals, if_pos c0, if_pos c1, List.mem_append, List.mem_map] at h
          rcases h with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
          · exact key false c0 w' hw'
          · exact key true c1 w' hw'
        · simp only [svals, if_pos c0, if_neg c1, List.mem_append, List.mem_map,
            List.not_mem_nil, or_false] at h
          obtain ⟨w', hw', rfl⟩ := h
          exact key false c0 w' hw'
      · by_cases c1 : rule110 q.1 q.2 true = b
        · simp only [svals, if_neg c0, if_pos c1, List.mem_map, List.nil_append] at h
          obtain ⟨w', hw', rfl⟩ := h
          exact key true c1 w' hw'
        · simp only [svals, if_neg c0, if_neg c1, List.append_nil, List.not_mem_nil] at h

end R110

namespace R110

/-- **Recursion-free characterisation, backward direction.** -/
theorem mem_svals_of_facts : ∀ (l : List Bool) (q v : Q) (w : List Q),
    w.length = l.length + 1 → w.getD 0 dQ = q → w.getD l.length dQ = v →
    (∀ j, j < l.length → (w.getD j dQ).2 = (w.getD (j + 1) dQ).1) →
    (∀ j, j < l.length →
      rule110 (w.getD j dQ).1 (w.getD j dQ).2 (w.getD (j + 1) dQ).2 = l.getD j false) →
    w ∈ svals l q v
  | [], q, v, w, hl, h0, hlast, _hc, _hb => by
      simp only [List.length_nil] at hlast hl
      have hq : q = v := by rw [← h0, ← hlast]
      have hw : w = [q] := by
        cases w with
        | nil => simp at hl
        | cons a t =>
            cases t with
            | nil => simpa using h0
            | cons b t' => simp at hl
      subst hw
      simp only [svals, if_pos hq, List.mem_singleton]
  | b :: l, q, v, w, hl, h0, hlast, hc, hb => by
      have ih := fun (q' v' : Q) (w' : List Q) (hl' : w'.length = l.length + 1)
          (h0' : w'.getD 0 dQ = q') (hlast' : w'.getD l.length dQ = v')
          (hc' : ∀ j, j < l.length → (w'.getD j dQ).2 = (w'.getD (j + 1) dQ).1)
          (hb' : ∀ j, j < l.length → rule110 (w'.getD j dQ).1 (w'.getD j dQ).2
            (w'.getD (j + 1) dQ).2 = l.getD j false) =>
        mem_svals_of_facts l q' v' w' hl' h0' hlast' hc' hb'
      match w with
      | [] => simp at hl
      | a :: t =>
          have ha : a = q := by simpa using h0
          subst a
          have hlen : t.length = l.length + 1 := by simpa using hl
          have hc0 : q.2 = (t.getD 0 dQ).1 := by
            have h := hc 0 (by simp)
            simpa only [List.getD_cons_zero, List.getD_cons_succ] using h
          have hlast' : t.getD l.length dQ = v := by
            have h := hlast
            simpa only [List.length_cons, List.getD_cons_succ] using h
          have hcc : ∀ j, j < l.length → (t.getD j dQ).2 = (t.getD (j + 1) dQ).1 := by
            intro j hj
            have h := hc (j + 1) (by simp only [List.length_cons]; omega)
            simpa only [List.getD_cons_succ] using h
          have hbb : ∀ j, j < l.length →
              rule110 (t.getD j dQ).1 (t.getD j dQ).2 (t.getD (j + 1) dQ).2 =
                l.getD j false := by
            intro j hj
            have h := hb (j + 1) (by simp only [List.length_cons]; omega)
            simpa only [List.getD_cons_succ] using h
          have hfirst : t.getD 0 dQ = (q.2, (t.getD 0 dQ).2) :=
            Prod.ext hc0.symm rfl
          have hlab : rule110 q.1 q.2 (t.getD 0 dQ).2 = b := by
            have h := hb 0 (by simp)
            simpa only [List.getD_cons_zero, List.getD_cons_succ] using h
          have hmem : t ∈ svals l (q.2, (t.getD 0 dQ).2) v :=
            ih _ _ _ hlen hfirst hlast' hcc hbb
          cases hd : (t.getD 0 dQ).2
          · simp only [hd] at hlab hmem
            simp only [svals] at hlab ⊢
            rw [if_pos hlab]
            exact List.mem_append_left _ (List.mem_map_of_mem hmem)
          · simp only [hd] at hlab hmem
            simp only [svals] at hlab ⊢
            rw [if_pos hlab]
            exact List.mem_append_right _ (List.mem_map_of_mem hmem)

end R110

namespace R110

/-! ## Distinctness of the state-sequence enumeration -/

theorem nodup_map_cons : ∀ {l : List (List Q)} {a : Q}, l.Nodup → (l.map (fun w => a :: w)).Nodup
  | [], _, _ => by simp
  | x :: t, a, h => by
      have ht : t.Nodup := (List.nodup_cons.mp h).2
      have hx : x ∉ t := (List.nodup_cons.mp h).1
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_cons ht⟩
      intro hmem
      obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
      have hwx : w = x := by simpa using heq
      exact hx (hwx ▸ hw)

/-- `svals` enumerates state sequences without repetition. -/
theorem nodup_svals : ∀ (l : List Bool) (q v : Q), (svals l q v).Nodup
  | [], q, v => by
      by_cases h : q = v <;> simp [svals, h]
  | b :: l, q, v => by
      have ih : ∀ d : Bool, (svals l (q.2, d) v).Nodup := fun d => nodup_svals l _ _
      have hA : ∀ d : Bool, ((svals l (q.2, d) v).map (fun w => q :: w)).Nodup :=
        fun d => nodup_map_cons (ih d)
      have hdisj : ∀ (d d' : Bool), d ≠ d' →
          ∀ a ∈ (svals l (q.2, d) v).map (fun w => q :: w),
            ∀ b ∈ (svals l (q.2, d') v).map (fun w => q :: w), a ≠ b := by
        intro d d' hdd a ha b hb hab
        obtain ⟨w, hw, haw⟩ := List.mem_map.mp ha
        obtain ⟨w', hw', hbw⟩ := List.mem_map.mp hb
        have hww : w = w' := by
          have h1 : q :: w = q :: w' := by rw [haw, hab, hbw]
          simpa using h1
        have h1 := (svals_facts l (q.2, d) v w hw).2.1
        have h2 := (svals_facts l (q.2, d') v w' hw').2.1
        rw [hww] at h1
        rw [h1] at h2
        exact hdd (by simpa using h2)
      simp only [svals]
      by_cases c0 : rule110 q.1 q.2 false = b <;> by_cases c1 : rule110 q.1 q.2 true = b
      · rw [if_pos c0, if_pos c1, List.nodup_append]
        exact ⟨hA false, hA true, hdisj false true (by decide)⟩
      · rw [if_pos c0, if_neg c1, List.append_nil]
        exact hA false
      · rw [if_neg c0, if_pos c1, List.nil_append]
        exact hA true
      · rw [if_neg c0, if_neg c1, List.nil_append]
        simp

end R110

namespace R110

open Rule110SpecBridge (fibre rows mem_fibre rows_nodup stepRow_eq_iff prevIdx nextIdx prevIdx_lt nextIdx_lt)

/-! ## Rows of width `n` and their wrap-around pair -/

/-- The row cut out of a state sequence: second components of the first `n` states. -/
def rowOf (n : Nat) (w : List Q) : List Bool :=
  (List.range n).map (fun i => (w.getD i dQ).2)

/-- The closed state sequence reconstructed from a row and its wrap-around cut. -/
def walkOf (n : Nat) (x : List Bool) : List Q :=
  (List.range (n + 1)).map (fun j =>
    (x.getD ((j + n - 1) % n) false, x.getD (j % n) false))

/-- The wrap-around pair `(x_{n-1}, x_0)` of a row. -/
def pairOf (n : Nat) (x : List Bool) : Q := (x.getD (n - 1) false, x.getD 0 false)

theorem getD_map_range {α : Type} (k : Nat) (f : Nat → α) (d : α) (j : Nat) :
    ((List.range k).map f).getD j d = if j < k then f j else d := by
  by_cases h : j < k
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, if_pos h]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (by rw [List.length_range]; omega), if_neg h]
    rfl

theorem rowOf_length (n : Nat) (w : List Q) : (rowOf n w).length = n := by
  simp [rowOf]

theorem rowOf_getD (n : Nat) (w : List Q) {i : Nat} (h : i < n) :
    (rowOf n w).getD i false = (w.getD i dQ).2 := by
  rw [rowOf, getD_map_range, if_pos h]

theorem rowOf_getD_ite (n : Nat) (w : List Q) (j : Nat) :
    (rowOf n w).getD j false = if j < n then (w.getD j dQ).2 else false := by
  rw [rowOf, getD_map_range]

theorem walkOf_length (n : Nat) (x : List Bool) : (walkOf n x).length = n + 1 := by
  simp [walkOf]

theorem walkOf_getD (n : Nat) (x : List Bool) {j : Nat} (h : j < n + 1) :
    (walkOf n x).getD j dQ = (x.getD ((j + n - 1) % n) false, x.getD (j % n) false) := by
  rw [walkOf, getD_map_range, if_pos h]

/-! ## A closed state sequence is a row of the locked `Spec.stepRow` fibre -/

theorem rowOf_stepRow {l : List Bool} (hn : 0 < l.length) (q : Q) {w : List Q}
    (hw : w ∈ svals l q q) :
    stepRow (rowOf l.length w) = l ∧ pairOf l.length (rowOf l.length w) = q := by
  obtain ⟨hwl, hfirst0, hlast0, hcons, hlab⟩ := svals_facts l q q w hw
  have hfirst : w.getD 0 dQ = w.getD l.length dQ := by rw [hfirst0, hlast0]
  have hprev : ∀ (k : Nat), k < l.length →
      (w.getD (prevIdx l.length k) dQ).2 = (w.getD k dQ).1 := by
    intro k _
    show (w.getD ((k + l.length - 1) % l.length) dQ).2 = (w.getD k dQ).1
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · subst hk0
      rw [zero_pred_mod hn]
      have h := hcons (l.length - 1) (by omega)
      rw [show l.length - 1 + 1 = l.length by omega, ← hfirst] at h
      exact h
    · rw [pred_mod hkp (by omega)]
      have h := hcons (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at h
  have hnext : ∀ (k : Nat), k < l.length →
      (w.getD (nextIdx l.length k) dQ).2 = (w.getD (k + 1) dQ).2 := by
    intro k _
    show (w.getD ((k + 1) % l.length) dQ).2 = (w.getD (k + 1) dQ).2
    rcases Nat.lt_or_ge (k + 1) l.length with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : k + 1 = l.length := by omega
      rw [heq, Nat.mod_self, hfirst]
  constructor
  · rw [stepRow_eq_iff (rowOf l.length w) l (rowOf_length _ _)]
    refine ⟨rfl, ?_⟩
    intro i
    have hi : i.val < l.length := i.isLt
    have hp : prevIdx l.length i.val < l.length := prevIdx_lt hn i.val
    have hnx : nextIdx l.length i.val < l.length := nextIdx_lt hn i.val
    rw [rowOf_getD l.length w hp, rowOf_getD l.length w hi, rowOf_getD l.length w hnx,
      hprev i.val hi, hnext i.val hi]
    exact (hlab i.val hi).symm
  · have h1 : (rowOf l.length w).getD (l.length - 1) false =
        (w.getD (l.length - 1) dQ).2 := rowOf_getD l.length w (by omega)
    have h2 : (rowOf l.length w).getD 0 false = (w.getD 0 dQ).2 := rowOf_getD l.length w hn
    have h := hcons (l.length - 1) (by omega)
    rw [show l.length - 1 + 1 = l.length by omega, hlast0] at h
    unfold pairOf
    rw [h1, h2, hfirst0, h]

/-! ## A fibre row reconstructs a closed state sequence -/

theorem walkOf_mem {l : List Bool} (hn : 0 < l.length) {x : List Bool}
    (hx : x ∈ fibre l.length l) :
    walkOf l.length x ∈ svals l (pairOf l.length x) (pairOf l.length x) := by
  obtain ⟨hxlen, hxstep⟩ := mem_fibre.mp hx
  obtain ⟨-, hstep⟩ := (stepRow_eq_iff x l hxlen).mp hxstep
  refine mem_svals_of_facts l (pairOf l.length x) (pairOf l.length x) (walkOf l.length x)
    (by rw [walkOf_length]) ?_ ?_ ?_ ?_
  · unfold pairOf
    rw [walkOf_getD l.length x (by omega), zero_pred_mod hn, Nat.zero_mod]
  · unfold pairOf
    rw [walkOf_getD l.length x (by omega), double_pred_mod hn, Nat.mod_self]
  · intro j hj
    rw [walkOf_getD l.length x (by omega), walkOf_getD l.length x (by omega)]
    show x.getD (j % l.length) false = x.getD ((j + 1 + l.length - 1) % l.length) false
    have h1 : (j + 1 + l.length - 1) % l.length = j % l.length := by
      rw [show j + 1 + l.length - 1 = (j + l.length) by omega, Nat.add_mod_right]
    rw [h1]
  · intro j hj
    rw [walkOf_getD l.length x (by omega), walkOf_getD l.length x (by omega)]
    rw [Nat.mod_eq_of_lt hj]
    show rule110 (x.getD (prevIdx l.length j) false) (x.getD j false)
        (x.getD (nextIdx l.length j) false) = l.getD j false
    exact (hstep ⟨j, hj⟩).symm

/-! ## The two round trips -/

theorem rowOf_walkOf {n : Nat} {x : List Bool} (hx : x.length = n) :
    rowOf n (walkOf n x) = x := by
  apply List.ext_getElem
  · rw [rowOf_length, hx]
  · intro i h1 h2
    have hi : i < n := by simpa [rowOf_length] using h1
    rw [List.getElem_eq_getD (h := h1) false, List.getElem_eq_getD (h := h2) false,
      rowOf_getD n (walkOf n x) hi, walkOf_getD n x (by omega), Nat.mod_eq_of_lt hi]

theorem walkOf_rowOf {l : List Bool} (hn : 0 < l.length) (q : Q) {w : List Q}
    (hw : w ∈ svals l q q) : walkOf l.length (rowOf l.length w) = w := by
  obtain ⟨hwl, hfirst, hlast, hcons, -⟩ := svals_facts l q q w hw
  have hfl : w.getD 0 dQ = w.getD l.length dQ := by rw [hfirst, hlast]
  apply List.ext_getElem
  · rw [walkOf_length, hwl]
  · intro j hj1 hj2
    have hj : j < l.length + 1 := by simpa [walkOf_length] using hj1
    rw [List.getElem_eq_getD (h := hj1) dQ, List.getElem_eq_getD (h := hj2) dQ,
      walkOf_getD l.length (rowOf l.length w) hj]
    rcases Nat.lt_or_ge j l.length with hlt | hge
    · have h1 : (rowOf l.length w).getD ((j + l.length - 1) % l.length) false =
          (w.getD ((j + l.length - 1) % l.length) dQ).2 := by
        rw [rowOf_getD_ite, if_pos (Nat.mod_lt _ hn)]
      have h2 : (rowOf l.length w).getD (j % l.length) false =
          (w.getD (j % l.length) dQ).2 := by
        rw [rowOf_getD_ite, if_pos (Nat.mod_lt _ hn)]
      rw [h1, h2, Nat.mod_eq_of_lt hlt]
      have hprev : (w.getD ((j + l.length - 1) % l.length) dQ).2 = (w.getD j dQ).1 := by
        rcases Nat.eq_zero_or_pos j with hj0 | hjp
        · subst hj0
          rw [zero_pred_mod hn]
          have h := hcons (l.length - 1) (by omega)
          rw [show l.length - 1 + 1 = l.length by omega, ← hfl] at h
          exact h
        · rw [pred_mod hjp (by omega)]
          have h := hcons (j - 1) (by omega)
          rwa [show j - 1 + 1 = j by omega] at h
      rw [hprev]
    · have heq : j = l.length := by omega
      subst heq
      have h1 : (rowOf l.length w).getD ((l.length + l.length - 1) % l.length) false =
          (w.getD (l.length - 1) dQ).2 := by
        rw [rowOf_getD_ite, if_pos (Nat.mod_lt _ hn), double_pred_mod hn]
      have h2 : (rowOf l.length w).getD (l.length % l.length) false =
          (w.getD 0 dQ).2 := by
        rw [rowOf_getD_ite, if_pos (Nat.mod_lt _ hn), Nat.mod_self]
      rw [h1, h2, hfirst, hlast]
      have h := hcons (l.length - 1) (by omega)
      rw [show l.length - 1 + 1 = l.length by omega, hlast, ← hfirst] at h
      rw [h, hfirst]

end R110

namespace R110

/-! ## Counting lemmas for explicit bijections of enumerations -/

theorem nodup_map_of_inj_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup →
      (∀ a, a ∈ l → ∀ a', a' ∈ l → f a = f a' → a = a') → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: t, h, hinj => by
      have ht : t.Nodup := (List.nodup_cons.mp h).2
      have ha : a ∉ t := (List.nodup_cons.mp h).1
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_of_inj_on f ht (fun b hb b' hb' heq =>
        hinj b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb') heq)⟩
      intro hmem
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hab : a = b := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hfb.symm
      exact ha (hab ▸ hb)

theorem nodup_filter_of_nodup {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ (p : α → Bool), (l.filter p).Nodup
  | [], _, _ => by simp
  | a :: t, h, p => by
      have ht : t.Nodup := (List.nodup_cons.mp h).2
      by_cases hp : p a = true
      · rw [List.filter_cons_of_pos hp, List.nodup_cons]
        exact ⟨fun hmem => (List.nodup_cons.mp h).1 (List.mem_filter.mp hmem).1,
          nodup_filter_of_nodup ht p⟩
      · rw [List.filter_cons_of_neg hp]
        exact nodup_filter_of_nodup ht p

/-- Two enumerations have the same length when there are mutually inverse
maps between them, each carrying the other's elements to elements. -/
theorem length_eq_of_maps {α β : Type} {l : List α} {m : List β} (f : α → β) (g : β → α)
    (hl : l.Nodup) (hm : m.Nodup)
    (hf : ∀ a, a ∈ l → f a ∈ m) (hg : ∀ b, b ∈ m → g b ∈ l)
    (hgf : ∀ a, a ∈ l → g (f a) = a) (hfg : ∀ b, b ∈ m → f (g b) = b) :
    l.length = m.length := by
  have hinjf : ∀ a, a ∈ l → ∀ a', a' ∈ l → f a = f a' → a = a' := by
    intro a ha a' ha' heq
    rw [← hgf a ha, ← hgf a' ha', heq]
  have hinjg : ∀ b, b ∈ m → ∀ b', b' ∈ m → g b = g b' → b = b' := by
    intro b hb b' hb' heq
    rw [← hfg b hb, ← hfg b' hb', heq]
  have h1 : l.length ≤ m.length := by
    have hnd : (l.map f).Nodup := nodup_map_of_inj_on f hl hinjf
    have hsub : l.map f ⊆ m := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hf a ha
    have := List.Nodup.length_le_of_subset hnd hsub
    simpa using this
  have h2 : m.length ≤ l.length := by
    have hnd : (m.map g).Nodup := nodup_map_of_inj_on g hm hinjg
    have hsub : m.map g ⊆ l := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact hg b hb
    have := List.Nodup.length_le_of_subset hnd hsub
    simpa using this
  omega

/-! ## The per-cut multiplicity identity -/

/-- For each of the four states `q`, the number of closed labelled state
sequences from `q` is exactly the number of fibre rows whose wrap-around pair
is `q`. -/
theorem svals_length_eq_fibre_part {l : List Bool} (hn : 0 < l.length) (q : Q) :
    (svals l q q).length =
      ((Rule110SpecBridge.fibre l.length l).filter (fun x => decide (pairOf l.length x = q))).length := by
  refine length_eq_of_maps (rowOf l.length) (walkOf l.length) (nodup_svals l q q)
    (nodup_filter_of_nodup (Rule110SpecBridge.fibre_nodup _ _) _) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hstep, hpair⟩ := rowOf_stepRow hn q hw
    rw [List.mem_filter, Rule110SpecBridge.mem_fibre, decide_eq_true_eq]
    exact ⟨⟨rowOf_length _ _, hstep⟩, hpair⟩
  · intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    rw [← hx.2]
    exact walkOf_mem hn hx.1
  · intro w hw
    exact walkOf_rowOf hn q hw
  · intro x hx
    exact rowOf_walkOf (Rule110SpecBridge.mem_fibre.mp (List.mem_filter.mp hx).1).1

/-! ## Collapsing the four-way cut partition -/

/-- Splitting an enumeration by the four values of a `Q`-valued statistic. -/
theorem length_eq_qsum_filter {α : Type} (L : List α) (f : α → Q) :
    L.length = qsum (fun q => (L.filter (fun x => decide (f x = q))).length) := by
  induction L with
  | nil => simp [qsum]
  | cons a t ih =>
      have hstep : ∀ q : Q, ((a :: t).filter (fun x => decide (f x = q))).length =
          (if f a = q then 1 else 0) + (t.filter (fun x => decide (f x = q))).length := by
        intro q
        by_cases h : f a = q
        · rw [List.filter_cons_of_pos (by simp [h]), List.length_cons, if_pos h]
          omega
        · rw [List.filter_cons_of_neg (by simp [h]), if_neg h]
          omega
      have hone : (if f a = (false, false) then 1 else 0) + (if f a = (false, true) then 1 else 0)
          + (if f a = (true, false) then 1 else 0) + (if f a = (true, true) then 1 else 0) = 1 := by
        obtain ⟨u, v⟩ := f a
        cases u <;> cases v <;> rfl
      simp only [qsum] at ih ⊢
      rw [hstep (false, false), hstep (false, true), hstep (true, false), hstep (true, true),
        List.length_cons]
      omega

end R110

namespace R110

/-! ## The universal Nat-multiplicity predecessor count -/

/-- **The trace of the transfer product counts the locked fibre, with
multiplicity, at every positive width.** -/
theorem traceNat_eq_fibre_length (l : List Bool) (hn : 0 < l.length) :
    traceNat l = (Rule110SpecBridge.fibre l.length l).length := by
  rw [traceNat_eq_closed]
  rw [show (fun q => seg l q q) = (fun q =>
      ((Rule110SpecBridge.fibre l.length l).filter
        (fun x => decide (pairOf l.length x = q))).length) from by
    funext q
    rw [← svals_length_eq_seg l q q, svals_length_eq_fibre_part hn q]]
  exact (length_eq_qsum_filter (Rule110SpecBridge.fibre l.length l) (pairOf l.length)).symm

/-- **The requested statement**: the `Nat` trace of the locked transfer product
at width `n` equals the length of the enumerated predecessor fibre of
`List.ofFn y` under the locked `Spec.stepRow`. -/
theorem traceNat_ofFn_eq_fibre {n : Nat} (hn : 0 < n) (y : Fin n → Bool) :
    traceNat (List.ofFn y) = (Rule110SpecBridge.fibre n (List.ofFn y)).length := by
  have h : (List.ofFn y).length = n := List.length_ofFn
  have H := traceNat_eq_fibre_length (List.ofFn y) (by rw [h]; exact hn)
  rwa [h] at H

end R110

namespace R110

/-! ## Weighted `Nat` pushforward over the exhaustive enumeration

`sum_stepRow_weight` is the general pushforward identity for *any* weight
`w : List Bool → Nat`:

  `Σ_{x ∈ rows n} w (stepRow x) = Σ_{y ∈ rows n} w y * (fibre n y).length`.

Composed with `traceNat_eq_fibre_length` it becomes the trace form
`pushforward_weighted_trace`. -/

/-- Summing a pointwise sum. -/
theorem sum_map_add {α : Type} (l : List α) (g h : α → Nat) :
    (l.map (fun x => g x + h x)).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl

/-- A `nodup` enumeration selects a unique match. -/
theorem sum_map_ite_eq {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup) (w : α → Nat)
    (z : α) :
    (l.map (fun y => if z = y then w y else 0)).sum = if z ∈ l then w z else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ht : t.Nodup := (List.nodup_cons.mp h).2
      have ha : a ∉ t := (List.nodup_cons.mp h).1
      rw [List.map_cons, List.sum_cons, ih ht]
      by_cases hz : z = a
      · subst hz
        rw [if_pos rfl, if_pos (List.mem_cons_self ..), if_neg ha]
        omega
      · have hmem : z ∈ a :: t ↔ z ∈ t := by
          rw [List.mem_cons]
          constructor
          · rintro (h' | h')
            · exact absurd h' hz
            · exact h'
          · exact Or.inr
        by_cases hzt : z ∈ t
        · rw [if_pos hzt, if_pos (hmem.mpr hzt), if_neg hz]
          omega
        · rw [if_neg hzt, if_neg (fun hh => hzt (hmem.mp hh)), if_neg hz]

end R110

namespace R110

theorem sum_map_zero {α : Type} (l : List α) : (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem sum_weight_aux (M : List (List Bool)) (hM : M.Nodup) :
    ∀ (L : List (List Bool)) (w : List Bool → Nat),
      (∀ a, a ∈ L → stepRow a ∈ M) →
      (L.map (fun x => w (stepRow x))).sum =
        (M.map (fun y => w y * (L.filter (fun x => decide (stepRow x = y))).length)).sum
  | [], _, _ => by simp [sum_map_zero]
  | a :: t, w, hcl => by
      have hcl_t : ∀ b, b ∈ t → stepRow b ∈ M := fun b hb => hcl b (List.mem_cons_of_mem a hb)
      have ih := sum_weight_aux M hM t w hcl_t
      have hlen : ∀ y, ((a :: t).filter (fun x => decide (stepRow x = y))).length
          = (if stepRow a = y then 1 else 0)
            + (t.filter (fun x => decide (stepRow x = y))).length := by
        intro y
        by_cases h : stepRow a = y
        · rw [List.filter_cons_of_pos (by simp [h]), List.length_cons, if_pos h]
          omega
        · rw [List.filter_cons_of_neg (by simp [h]), if_neg h]
          omega
      have h1a : (M.map (fun y =>
            w y * ((a :: t).filter (fun x => decide (stepRow x = y))).length))
          = (M.map (fun y => w y * (if stepRow a = y then 1 else 0)
              + w y * (t.filter (fun x => decide (stepRow x = y))).length)) := by
        apply List.map_congr_left
        intro y _
        rw [hlen y, Nat.mul_add]
      have h1 := congrArg List.sum h1a
      have h2 : (M.map (fun y => w y * (if stepRow a = y then 1 else 0)
            + w y * (t.filter (fun x => decide (stepRow x = y))).length)).sum
          = (M.map (fun y => w y * (if stepRow a = y then 1 else 0))).sum
            + (M.map (fun y =>
                w y * (t.filter (fun x => decide (stepRow x = y))).length)).sum :=
        sum_map_add M _ _
      have h3 : (M.map (fun y => w y * (if stepRow a = y then 1 else 0))).sum
          = w (stepRow a) := by
        have h3a : (M.map (fun y => w y * (if stepRow a = y then 1 else 0))).sum
            = (M.map (fun y => if stepRow a = y then w y else 0)).sum := by
          have : (M.map (fun y => w y * (if stepRow a = y then 1 else 0)))
              = (M.map (fun y => if stepRow a = y then w y else 0)) := by
            apply List.map_congr_left
            intro y _
            by_cases h : stepRow a = y <;> simp [h]
          rw [this]
        rw [h3a, sum_map_ite_eq M hM w (stepRow a),
          if_pos (hcl a (List.mem_cons_self ..))]
      rw [List.map_cons, List.sum_cons, h1, h2, h3, ih]

/-- **The weighted `Nat` pushforward of one locked `Spec.stepRow` step** over
the exhaustive enumeration of all width-`n` rows, for an arbitrary weight. -/
theorem sum_stepRow_weight (n : Nat) (w : List Bool → Nat) :
    ((Rule110SpecBridge.rows n).map (fun x => w (stepRow x))).sum =
      ((Rule110SpecBridge.rows n).map (fun y =>
        w y * (Rule110SpecBridge.fibre n y).length)).sum := by
  have hcl : ∀ a, a ∈ Rule110SpecBridge.rows n → stepRow a ∈ Rule110SpecBridge.rows n := by
    intro a ha
    rw [Rule110SpecBridge.mem_rows] at ha ⊢
    rw [Rule110SpecBridge.length_stepRow, ha]
  exact sum_weight_aux (Rule110SpecBridge.rows n) (Rule110SpecBridge.rows_nodup n)
    (Rule110SpecBridge.rows n) w hcl

/-- **The weighted pushforward in trace form**: the `Nat` trace weights of the
output rows, summed over the exhaustive enumeration, are exactly the weighted
outputs of the enumeration. -/
theorem pushforward_weighted_trace {n : Nat} (hn : 0 < n) (w : List Bool → Nat) :
    ((Rule110SpecBridge.rows n).map (fun x => w (stepRow x))).sum =
      ((Rule110SpecBridge.rows n).map (fun y => w y * traceNat y)).sum := by
  rw [sum_stepRow_weight n w]
  have key : (Rule110SpecBridge.rows n).map (fun y => w y * (Rule110SpecBridge.fibre n y).length)
      = (Rule110SpecBridge.rows n).map (fun y => w y * traceNat y) := by
    apply List.map_congr_left
    intro y hy
    have hlen : y.length = n := Rule110SpecBridge.mem_rows.mp hy
    have H : traceNat y = (Rule110SpecBridge.fibre n y).length := by
      have := traceNat_eq_fibre_length y (by rw [hlen]; exact hn)
      rwa [hlen] at this
    rw [H]
  rw [key]

end R110

namespace R110

/-! ## Consequences and small fixed controls

The controls below are finite `decide` checks against the *locked*
`Spec.stepRow`; they are corroboration only.  The universal statements
`traceNat_eq_fibre_length`, `traceNat_ofFn_eq_fibre`, `sum_stepRow_weight` and
`pushforward_weighted_trace` are proved for every width and do not use them. -/

theorem sum_map_one {α : Type} (l : List α) : (l.map (fun _ => (1 : Nat))).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; omega

/-- Total predecessor mass: the fibre weights of the exhaustive enumeration add
up to the number of rows, `2 ^ n`. -/
theorem sum_fibre_length (n : Nat) :
    ((Rule110SpecBridge.rows n).map (fun y => (Rule110SpecBridge.fibre n y).length)).sum
      = 2 ^ n := by
  have h := sum_stepRow_weight n (fun _ => 1)
  simp only [sum_map_one, Nat.one_mul] at h
  rw [← h, ← Rule110SpecBridge.rows_length]

/-- Width one, output `false`: the locked restriction really has two
predecessors (both `0` and `1`), so the count is a multiplicity, not a parity. -/
theorem width1_stepRow_fibre_false : (Rule110SpecBridge.fibre 1 [false]).length = 2 := by decide

/-- Width one, output `true`: the locked restriction has no predecessor at
all.  `false` has weight exactly 2. -/
theorem width1_stepRow_fibre_true : (Rule110SpecBridge.fibre 1 [true]).length = 0 := by decide

/-- Width one, both output rows, against the actual locked `Spec.stepRow`. -/
theorem width1_controls :
    traceNat [false] = (Rule110SpecBridge.fibre 1 [false]).length ∧
    traceNat [true] = (Rule110SpecBridge.fibre 1 [true]).length ∧
    (Rule110SpecBridge.fibre 1 [false]).length = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Width two, all four output rows: the width-two image `{00, 11}` is a
control only, the trace keeps the multiplicities `2, 0, 0, 2`. -/
theorem width2_controls :
    traceNat [false, false] = (Rule110SpecBridge.fibre 2 [false, false]).length ∧
    traceNat [false, true] = (Rule110SpecBridge.fibre 2 [false, true]).length ∧
    traceNat [true, false] = (Rule110SpecBridge.fibre 2 [true, false]).length ∧
    traceNat [true, true] = (Rule110SpecBridge.fibre 2 [true, true]).length ∧
    (Rule110SpecBridge.fibre 2 [false, false]).length = 2 ∧
    (Rule110SpecBridge.fibre 2 [true, true]).length = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The weighted pushforward checked on the locked enumeration at width two
with the indicator weight of the row `00`. -/
theorem width2_pushforward_control :
    ((Rule110SpecBridge.rows 2).map
        (fun x => if stepRow x = [false, false] then 1 else 0)).sum
      = ((Rule110SpecBridge.rows 2).map
        (fun y => (if y = [false, false] then 1 else 0)
          * (Rule110SpecBridge.fibre 2 y).length)).sum := by
  decide

/-- The weighted pushforward checked on the locked enumeration at width three
with the indicator weight of the row `111`. -/
theorem width3_pushforward_control :
    ((Rule110SpecBridge.rows 3).map
        (fun x => if stepRow x = [true, true, true] then 1 else 0)).sum
      = ((Rule110SpecBridge.rows 3).map
        (fun y => (if y = [true, true, true] then 1 else 0)
          * (Rule110SpecBridge.fibre 3 y).length)).sum := by
  decide

/-- Total predecessor mass at widths one to four, against the locked update. -/
theorem sum_fibre_length_small :
    ((Rule110SpecBridge.rows 1).map (fun y => (Rule110SpecBridge.fibre 1 y).length)).sum = 2 ∧
    ((Rule110SpecBridge.rows 2).map (fun y => (Rule110SpecBridge.fibre 2 y).length)).sum = 4 ∧
    ((Rule110SpecBridge.rows 3).map (fun y => (Rule110SpecBridge.fibre 3 y).length)).sum = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end R110

namespace R110

/-- The primary target under its requested name. -/
theorem traceNat_eq_fibre {n : Nat} (hn : 0 < n) (y : Fin n → Bool) :
    traceNat (List.ofFn y) =
      (Rule110SpecBridge.fibre n (List.ofFn y)).length :=
  traceNat_ofFn_eq_fibre hn y

end R110

namespace R110

/-- Spot checks of the universal identity against the locked enumeration at
width four, for all sixteen output rows (finite corroboration only). -/
theorem width4_spot_checks :
    ((Rule110SpecBridge.rows 4).map (fun y => decide (traceNat y = (Rule110SpecBridge.fibre 4 y).length))).all
      (fun b => b) = true := by decide

/-- Spot check at width five for the single output row `00000`. -/
theorem width5_spot_check :
    traceNat [false, false, false, false, false]
      = (Rule110SpecBridge.fibre 5 [false, false, false, false, false]).length := by decide

/-- Weighted pushforward checked against the locked enumeration at width four. -/
theorem width4_pushforward_control :
    ((Rule110SpecBridge.rows 4).map
        (fun x => if stepRow x = [true, true, true, true] then 1 else 0)).sum
      = ((Rule110SpecBridge.rows 4).map
        (fun y => (if y = [true, true, true, true] then 1 else 0)
          * (Rule110SpecBridge.fibre 4 y).length)).sum := by decide

end R110
