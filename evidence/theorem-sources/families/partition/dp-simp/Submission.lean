import Spec

namespace Submission

def S (q : Nat) (f : Nat → Nat) : Nat :=
  ((List.range q).map f).foldl (· + ·) 0

theorem partAux_eq_S (k n : Nat) :
    partAux (k + 1) n = S (n / (k + 1) + 1) (fun j => partAux k (n - j * (k + 1))) := rfl

theorem foldl_eq_add (a : Nat) : ∀ l : List Nat, l.foldl (· + ·) a = a + l.foldl (· + ·) 0
  | [] => by simp
  | b :: bs => by
    have ih₁ := foldl_eq_add (a + b) bs
    have ih₂ := foldl_eq_add b bs
    simp only [List.foldl_cons, Nat.zero_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]; omega

theorem S_succ (q : Nat) (f : Nat → Nat) :
    S (q + 1) f = f 0 + S q (fun j => f j.succ) := by
  unfold S
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  show List.foldl (· + ·) (0 + f 0) (List.map (fun j => f j.succ) (List.range q)) = _
  rw [Nat.zero_add, foldl_eq_add]

theorem S_congr : ∀ (q : Nat) (f g : Nat → Nat),
    (∀ j, j < q → f j = g j) → S q f = S q g
  | 0, _, _, _ => rfl
  | q + 1, f, g, h => by
    rw [S_succ, S_succ, h 0 (by omega)]
    congr 1
    exact S_congr q _ _ (fun j hj => h j.succ (by omega))

theorem partAux_coin (k n : Nat) :
    partAux (k + 1) n =
      partAux k n + (if k + 1 ≤ n then partAux (k + 1) (n - (k + 1)) else 0) := by
  have hd : 0 < k + 1 := by omega
  rw [partAux_eq_S, S_succ]
  simp only [Nat.zero_mul, Nat.sub_zero]
  by_cases hle : k + 1 ≤ n
  · rw [if_pos hle]
    have hq : n / (k + 1) = (n - (k + 1)) / (k + 1) + 1 := Nat.div_eq_sub_div hd hle
    rw [partAux_eq_S k (n - (k + 1)), ← hq]
    congr 1
    apply S_congr
    intro j hj
    have h1 : j.succ * (k + 1) ≤ n := by
      have h2 : j.succ ≤ n / (k + 1) := by omega
      calc j.succ * (k + 1) ≤ (n / (k + 1)) * (k + 1) := Nat.mul_le_mul_right _ h2
        _ ≤ n := Nat.div_mul_le_self n (k + 1)
    have h3 : j.succ * (k + 1) = j * (k + 1) + (k + 1) := Nat.succ_mul _ _
    have h4 : n - j.succ * (k + 1) = n - (k + 1) - j * (k + 1) := by omega
    rw [h4]
  · rw [if_neg hle]
    have hzero : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hzero]
    rfl

/-! ## Fused ascending scan producing one DP row -/

/-- `rowStepGo kk m prev acc` walks `prev` (the previous row from index `m` upward),
keeping the new row's prefix in `acc` in reverse order. The new value at index `m` is
`prev[m] + acc[kk-1]`, where `acc[kk-1]` is exactly the new value at `m - kk`. -/
def rowStepGo (kk m : Nat) (prev acc : List Nat) : List Nat :=
  match prev with
  | [] => acc.reverse
  | p :: ps =>
    let cur := p + (if kk ≤ m then acc.getD (kk - 1) 0 else 0)
    rowStepGo kk (m + 1) ps (cur :: acc)

theorem rowStepGo_correct (k : Nat) :
    ∀ (prev acc : List Nat) (m : Nat),
      acc.length = m →
      (∀ j, j < prev.length → prev.getD j 0 = partAux k (m + j)) →
      (∀ j, j < acc.length → acc.getD j 0 = partAux (k + 1) (m - 1 - j)) →
      rowStepGo (k + 1) m prev acc =
        acc.reverse ++ (List.range prev.length).map (fun j => partAux (k + 1) (m + j))
  | [], acc, m, hlen, _, _ => by simp [rowStepGo]
  | p :: ps, acc, m, hlen, hprev, hacc => by
    have hp : p = partAux k m := by simpa using hprev 0 (by simp)
    have hcur : p + (if k + 1 ≤ m then acc.getD (k + 1 - 1) 0 else 0) = partAux (k + 1) m := by
      rw [partAux_coin k m, hp]
      by_cases h : k + 1 ≤ m
      · rw [if_pos h, if_pos h, hacc (k + 1 - 1) (by omega)]
        have hmm : m - 1 - (k + 1 - 1) = m - (k + 1) := by omega
        simp only [hmm]
      · rw [if_neg h, if_neg h]
    show rowStepGo (k + 1) (m + 1) ps
        ((p + (if k + 1 ≤ m then acc.getD (k + 1 - 1) 0 else 0)) :: acc) = _
    rw [hcur, rowStepGo_correct k ps ((partAux (k + 1) m) :: acc) (m + 1)]
    · rw [List.reverse_cons, List.append_assoc, List.singleton_append,
          show (p :: ps).length = ps.length + 1 from rfl,
          List.range_succ_eq_map, List.map_cons, Nat.add_zero]
      congr 2
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      congr 1
      omega
    · simp [hlen]
    · intro j hj
      have h1 := hprev (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
    · intro j hj
      match j with
      | 0 => simp
      | j' + 1 =>
        have hlt : j' < acc.length := by simpa using hj
        simp only [List.getD_cons_succ]
        rw [hacc j' hlt]
        congr 1
        omega

/-! ## Rows and the DP implementation -/

theorem getD_map_range (f : Nat → Nat) {m j : Nat} (hj : j < m) :
    ((List.range m).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- Row `k` of the DP: the values `partAux k 0, ..., partAux k n`. -/
def scanRows (n : Nat) : Nat → List Nat
  | 0 => 1 :: (List.range n).map (fun _ => 0)
  | k + 1 => rowStepGo (k + 1) 0 (scanRows n k) []

/-- The readable implementation: build rows up to `k = n`, read cell `n`. -/
def impl (n : Nat) : Nat := (scanRows n n).getD n 0

/-- The locked specification, restated for this probe. -/
theorem scanRows_eq (n : Nat) : ∀ k : Nat,
    scanRows n k = (List.range (n + 1)).map (fun m => partAux k m)
  | 0 => by
    show 1 :: (List.range n).map (fun _ => 0) = _
    rw [List.range_succ_eq_map, List.map_cons]
    simp [partAux]
  | k + 1 => by
    show rowStepGo (k + 1) 0 (scanRows n k) [] = _
    rw [scanRows_eq n k, rowStepGo_correct k]
    · rw [List.reverse_nil, List.nil_append, List.length_map, List.length_range]
      congr 1
      funext m
      rw [Nat.zero_add]
    · simp
    · intro j hj
      rw [getD_map_range (fun m => partAux k m) (by simpa using hj)]
      rw [Nat.zero_add]
    · intro j hj
      simp at hj

theorem impl_correct : ∀ n, impl n = partitionSpec n := fun n => by
  unfold impl partitionSpec
  rw [scanRows_eq n n]
  rw [getD_map_range (fun m => partAux n m) (by simp)]

end Submission

#print axioms Submission.impl_correct
#print axioms Submission.impl
