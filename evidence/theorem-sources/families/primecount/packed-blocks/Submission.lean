import Spec

/-!
# Prime counting by a packed block vector and a single modular reduction

Integer `i` occupies the bit block `[width n * i, width n * (i+1))` of one `Nat`,
and block `i` is `1` exactly when `i` is prime.  The block width is chosen so the
digit sum (base `2^(width n)`) is smaller than `2^(width n) - 1`; since
`2^(width n) ≡ 1 (mod 2^(width n) - 1)` that digit sum — the number of surviving
blocks — is the whole number modulo `2^(width n) - 1`.

Only core `Nat`/`Finset`/`List` material is used (`import Spec` is the sole import).
-/

namespace Submission

/-! ### Definitions -/

/-- Bits reserved per integer: `n < 2 ^ width n`. -/
def width (n : Nat) : Nat := Nat.log2 n + 2

/-- Strike limit `2 ^ (log2 n / 2 + 1) ≥ √n`. -/
def bound (n : Nat) : Nat := 1 <<< (Nat.log2 n / 2 + 1)

/-- Blocks `0, …, K-1` set: `rep s K = ∑_{k<K} 2^(s*k)`. -/
def rep (s K : Nat) : Nat := ((1 <<< (s * K)) - 1) / ((1 <<< s) - 1)

/-- Blocks `2, …, n`. -/
def cand (n : Nat) : Nat := (1 <<< (2 * width n)) * rep (width n) (n - 1)

/-- Blocks `d*k` for `2 ≤ k ≤ n/d`. -/
def strike (n d : Nat) : Nat := (1 <<< (2 * width n * d)) * rep (width n * d) (n / d - 1)

/-- All proper multiples of all `d ∈ [2, bound n]`. -/
def marks (n : Nat) : Nat :=
  (List.range (bound n - 1)).foldl (fun acc k => acc ||| strike n (k + 2)) 0

/-- Candidates with struck blocks cleared. -/
def surv (n : Nat) : Nat := cand n ^^^ (cand n &&& marks n)

/-- Number of surviving blocks = number of primes `≤ n`. -/
def impl (n : Nat) : Nat := (surv n) % ((1 <<< width n) - 1)

theorem width_pos (n : Nat) : 0 < width n := by unfold width; omega

theorem pow_eq_shift (s : Nat) : (2 : Nat) ^ s = 1 <<< s := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-! ### `rep` as a geometric series -/

theorem geom_aux (B K : Nat) (hB : 1 ≤ B) :
    ((List.range K).map (fun k => B ^ k)).sum * (B - 1) + 1 = B ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, add_zero, Nat.pow_succ]
    have hBK : 0 < B ^ K := Nat.pow_pos (by omega)
    have ih' : ((List.range K).map (fun k => B ^ k)).sum * (B - 1) = B ^ K - 1 := by omega
    have hdist : B ^ K * (B - 1) = B ^ K * B - B ^ K := by
      rw [Nat.mul_sub_left_distrib (B ^ K) B 1, Nat.mul_one]
    have hle : B ^ K ≤ B ^ K * B := by
      have h : B ^ K * 1 ≤ B ^ K * B := Nat.mul_le_mul_left _ (by omega : 1 ≤ B)
      simpa using h
    rw [Nat.add_mul, hdist, ih']
    omega

theorem rep_eq_gsum (s K : Nat) (hs : 0 < s) :
    rep s K = ((List.range K).map (fun k => 2 ^ (s * k))).sum := by
  set G := ((List.range K).map (fun k => 2 ^ (s * k))).sum with hG
  have hpos : 0 < (1 <<< s) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have : 1 < 2 ^ s := Nat.one_lt_two_pow (by omega)
    omega
  have hB : 1 ≤ (1 <<< s) := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hmap : ((List.range K).map (fun k => (1 <<< s) ^ k)) = ((List.range K).map (fun k => 2 ^ (s * k))) := by
    apply List.map_congr_left
    intro k _
    rw [← pow_eq_shift s, ← Nat.pow_mul, Nat.mul_comm]
  have hpow : (1 <<< s) ^ K = 1 <<< (s * K) := by
    rw [← pow_eq_shift s, ← Nat.pow_mul, pow_eq_shift]
  have htel : G * ((1 <<< s) - 1) + 1 = 1 <<< (s * K) := by
    have h1 : G * ((1 <<< s) - 1) + 1 = (1 <<< s) ^ K := by
      rw [hG, ← hmap]
      exact geom_aux (1 <<< s) K hB
    rw [h1, hpow]
  have hmul : G * ((1 <<< s) - 1) = (1 <<< (s * K)) - 1 := Nat.eq_sub_of_add_eq htel
  have hmain : (1 <<< (s * K)) - 1 = ((1 <<< s) - 1) * G := by
    rw [mul_comm ((1 <<< s) - 1) G]
    exact hmul.symm
  rw [rep]
  exact Nat.div_eq_of_eq_mul_right hpos hmain

theorem rep_succ (s K : Nat) (hs : 0 < s) :
    rep s (K + 1) = 2 ^ (s * K) + rep s K := by
  rw [rep_eq_gsum s (K+1) hs, rep_eq_gsum s K hs, List.range_succ, List.map_append,
    List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  omega

theorem rep_lt_pow (s K : Nat) (hs : 0 < s) : rep s K < 2 ^ (s * K) := by
  induction K with
  | zero => simp [rep]
  | succ K ih =>
    rw [rep_succ s K hs, Nat.mul_succ, Nat.pow_add]
    have h2 : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    have h3 : 2 ^ (s * K) * 2 ≤ 2 ^ (s * K) * 2 ^ s := Nat.mul_le_mul_left _ h2
    omega

/-- The blocks of `rep` are exactly the multiples of `s` below `s * K`. -/
theorem rep_testBit (s K j : Nat) (hs : 0 < s) :
    (rep s K).testBit j = true ↔ ∃ k, k < K ∧ j = s * k := by
  induction K with
  | zero =>
    have h0 : rep s 0 = 0 := by simp [rep]
    rw [h0, Nat.zero_testBit]
    simp
  | succ K ih =>
    rw [rep_succ s K hs]
    have hb : rep s K < 2 ^ (s * K) := rep_lt_pow s K hs
    have key : (2 ^ (s * K) * 1 + rep s K).testBit j
        = if j < s * K then (rep s K).testBit j else (1 : Nat).testBit (j - s * K) :=
      Nat.testBit_two_pow_mul_add 1 hb j
    rw [Nat.mul_one] at key
    rw [key]
    split_ifs with hjk
    · rw [ih]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, Nat.lt_of_mul_lt_mul_left hjk, rfl⟩
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro h0
        have hle : j ≤ s * K := Nat.sub_eq_zero_iff_le.mp h0
        have hge : s * K ≤ j := Nat.le_of_not_lt hjk
        exact ⟨K, Nat.lt_succ_self K, Nat.le_antisymm hle hge⟩
      · rintro ⟨k, hk, rfl⟩
        have hK : k ≤ K := Nat.lt_succ_iff.mp hk
        have h1 : s * k ≤ s * K := Nat.mul_le_mul_left s hK
        have h2 : s * K ≤ s * k := Nat.le_of_not_lt hjk
        rw [Nat.le_antisymm h1 h2, Nat.sub_self]

/-- Bits of a shifted block vector are the shifted blocks. -/
theorem shift_testBit (t x j : Nat) :
    (x * 2 ^ t).testBit j = true ↔ t ≤ j ∧ x.testBit (j - t) = true := by
  rw [Nat.testBit_mul_two_pow]
  constructor
  · intro h1
    rw [Bool.and_eq_true] at h1
    exact ⟨of_decide_eq_true h1.1, h1.2⟩
  · rintro ⟨h1, h2⟩
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true_eq.mpr h1, h2⟩

theorem cand_testBit (n j : Nat) :
    (cand n).testBit j = true ↔ ∃ i, 2 ≤ i ∧ i ≤ n ∧ j = width n * i := by
  unfold cand
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm (2 ^ (2 * width n)) (rep (width n) (n - 1)),
    shift_testBit, rep_testBit _ _ _ (width_pos n)]
  constructor
  · rintro ⟨h1, k, hk, hjk⟩
    have hmul : 2 * width n = width n * 2 := Nat.mul_comm _ _
    have hj : j = width n * (k + 2) := by
      have h2 : j = (j - 2 * width n) + 2 * width n := (Nat.sub_add_cancel h1).symm
      rw [h2, hjk, hmul]
      ring
    exact ⟨k + 2, by omega, by omega, hj⟩
  · rintro ⟨i, hi2, hin, rfl⟩
    have hmul : 2 * width n = width n * 2 := Nat.mul_comm _ _
    refine ⟨?_, i - 2, by omega, ?_⟩
    · rw [hmul]
      exact Nat.mul_le_mul_left _ hi2
    · rw [hmul, ← Nat.mul_sub_left_distrib]

theorem strike_testBit (n d j : Nat) (hd : 0 < d) :
    (strike n d).testBit j = true ↔ ∃ k, 2 ≤ k ∧ k ≤ n / d ∧ j = width n * d * k := by
  unfold strike
  rw [Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mul_comm (2 ^ (2 * width n * d)) (rep (width n * d) (n / d - 1)),
    shift_testBit, rep_testBit _ _ _ (Nat.mul_pos (width_pos n) hd)]
  have hw := width_pos n
  constructor
  · rintro ⟨h1, k, hk, hjk⟩
    have hmul : 2 * width n * d = width n * d * 2 := by ring
    have hj : j = width n * d * (k + 2) := by
      have h2 : j = (j - 2 * width n * d) + 2 * width n * d := (Nat.sub_add_cancel h1).symm
      rw [h2, hjk, hmul]
      ring
    exact ⟨k + 2, by omega, by omega, hj⟩
  · rintro ⟨k, hk2, hk, rfl⟩
    have hmul : 2 * width n * d = width n * d * 2 := by ring
    refine ⟨?_, k - 2, by omega, ?_⟩
    · rw [hmul]
      exact Nat.mul_le_mul_left _ hk2
    · rw [hmul, ← Nat.mul_sub_left_distrib]

/-! ### The strike fold -/

theorem testBit_foldl_lor (L : List Nat) (g : Nat → Nat) (acc i : Nat) :
    (L.foldl (fun acc k => acc ||| g k) acc).testBit i
      = (acc.testBit i || L.any (fun k => (g k).testBit i)) := by
  induction L generalizing acc with
  | nil => simp
  | cons k L ih => rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem marks_testBit (n j : Nat) :
    (marks n).testBit j = true ↔
      ∃ d, 2 ≤ d ∧ d ≤ bound n ∧ ∃ k, 2 ≤ k ∧ k ≤ n / d ∧ j = width n * d * k := by
  unfold marks
  rw [testBit_foldl_lor]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [strike_testBit n (k + 2) j (by omega)] at h
    obtain ⟨m, hm2, hm, rfl⟩ := h
    exact ⟨k + 2, by omega, by omega, m, hm2, hm, rfl⟩
  · rintro ⟨d, hd2, hdb, k, hk2, hk, rfl⟩
    refine ⟨d - 2, by omega, ?_⟩
    have hdd : d - 2 + 2 = d := Nat.sub_add_cancel hd2
    rw [hdd, strike_testBit n d _ (by omega)]
    exact ⟨k, hk2, hk, rfl⟩

/-- Bit `j` survives exactly when it is a candidate block that is not struck. -/
theorem surv_testBit (n j : Nat) :
    ((surv n).testBit j = true) ↔ ((cand n).testBit j = true ∧ (marks n).testBit j = false) := by
  unfold surv
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases hc : (cand n).testBit j <;> cases hm : (marks n).testBit j <;> decide

/-! ### Bounds: `√n ≤ bound n` and `n < 2 ^ width n` -/

theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h]; exact Nat.two_pow_pos _
  · rw [Nat.log2_eq_log_two, ← Nat.log_lt_iff_lt_pow (b := 2) (by decide) (by omega : n ≠ 0)]
    omega

theorem lt_bound_sq (n : Nat) : n < bound n * bound n := by
  unfold bound
  rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_add]
  have h1 : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ n
  refine lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) ?_)
  omega

theorem sqrt_le_bound (n : Nat) : Nat.sqrt n ≤ bound n := by
  have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h2 : n < bound n * bound n := lt_bound_sq n
  exact Nat.le_of_lt (Nat.mul_self_lt_mul_self_iff.mp (lt_of_le_of_lt h1 h2))

/-- A composite `i ∈ [2, n]` is struck by its least prime factor. -/
theorem marked_of_composite (n i : Nat) (hi2 : 2 ≤ i) (hin : i ≤ n) (hp : ¬ i.Prime) :
    (marks n).testBit (width n * i) = true := by
  have hpos : 0 < i := by omega
  have hne : i ≠ 1 := by omega
  have hpmin : (Nat.minFac i).Prime := Nat.minFac_prime hne
  have hdvd : Nat.minFac i ∣ i := Nat.minFac_dvd i
  have hsq : Nat.minFac i * Nat.minFac i ≤ i := by
    simpa [Nat.pow_two] using Nat.minFac_sq_le_self hpos hp
  have hle_sqrt : Nat.minFac i ≤ Nat.sqrt i := Nat.le_sqrt.mpr hsq
  have hsqrt_n : Nat.sqrt i ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hin
  have hbound : Nat.sqrt n ≤ bound n := sqrt_le_bound n
  have hd2 : 2 ≤ Nat.minFac i := hpmin.two_le
  have hdiv2 : 2 ≤ i / Nat.minFac i := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < Nat.minFac i)]
    calc 2 * Nat.minFac i ≤ Nat.minFac i * Nat.minFac i := Nat.mul_le_mul_right _ hd2
      _ ≤ i := hsq
  rw [marks_testBit]
  exact ⟨Nat.minFac i, hd2, by omega, i / Nat.minFac i, hdiv2, Nat.div_le_div_right hin,
    by rw [Nat.mul_assoc, Nat.mul_div_cancel' hdvd]⟩

/-- For `2 ≤ i ≤ n` the block of `i` survives exactly when `i` is prime. -/
theorem surv_iff_prime (n i : Nat) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    (surv n).testBit (width n * i) = true ↔ Nat.Prime i := by
  constructor
  · intro h
    by_contra hp
    exact absurd (marked_of_composite n i hi2 hin hp) (by rw [(surv_testBit n (width n * i)).mp h |>.2]; decide)
  · intro hp
    refine (surv_testBit n (width n * i)).mpr
      ⟨(cand_testBit n (width n * i)).mpr ⟨i, hi2, hin, rfl⟩, ?_⟩
    have hfalse : (marks n).testBit (width n * i) = false := by
      rcases hb : (marks n).testBit (width n * i) with _ | _
      · rfl
      · exfalso
        rw [marks_testBit] at hb
        obtain ⟨d, hd2, hdb, k, hk2, hk, heq⟩ := hb
        have hw := width_pos n
        have heq' : width n * i = width n * (d * k) := by rw [heq, Nat.mul_assoc]
        have hdk : i = d * k := Nat.eq_of_mul_eq_mul_left hw heq'
        have hdvd : d ∣ i := ⟨k, hdk⟩
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
        · exact absurd h1 (by omega)
        · rw [h1] at hdk
          have hlt : i * 1 < i * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
    rw [hfalse]


/-! ### The primes below `n`, as a list -/

def primeList (k : Nat) : List Nat := (List.range (k + 1)).filter (fun m => decide (Nat.Prime m))

theorem mem_primeList {k m : Nat} : m ∈ primeList k ↔ m ≤ k ∧ Nat.Prime m := by
  simp only [primeList, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

theorem primeList_nodup (k : Nat) : (primeList k).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem primeList_toFinset (k : Nat) : (primeList k).toFinset = Nat.primesLE k := by
  ext p
  simp only [List.mem_toFinset, mem_primeList, Nat.mem_primesLE]

theorem primeList_length (k : Nat) : (primeList k).length = Nat.primeCounting k := by
  rw [← List.toFinset_card_of_nodup (primeList_nodup k), primeList_toFinset,
    Nat.primesLE_card_eq_primeCounting]

/-! ### Bits of a finite sum of distinct powers of two -/

theorem sum_two_pow_lt (L : Finset Nat) (a : Nat) (h : ∀ x ∈ L, x < a) :
    L.sum (fun i => 2 ^ i) < 2 ^ a := by
  induction L using Finset.induction_on_max generalizing a with
  | empty => simp
  | insert b s hb ih =>
    have hba : b < a := h b (Finset.mem_insert_self b s)
    have hb' : b ∉ s := fun hmem => absurd (hb b hmem) (by omega)
    have ihs : s.sum (fun i => 2 ^ i) < 2 ^ b :=
      ih b (fun x hx => hb x hx)
    have hins : (insert b s).sum (fun i => 2 ^ i) = 2 ^ b + s.sum (fun i => 2 ^ i) := by
      rw [Finset.sum_insert hb']
    rw [hins]
    have h2 : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by rw [Nat.pow_succ]; ring
    have h3 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem sum_two_pow_testBit (L : Finset Nat) :
    ∀ j, (L.sum (fun i => 2 ^ i)).testBit j = true ↔ j ∈ L := by
  induction L using Finset.induction_on_max with
  | empty => intro j; simp
  | insert a s ha ih =>
    intro j
    have ha' : a ∉ s := fun hmem => absurd (ha a hmem) (by omega)
    have hb : s.sum (fun i => 2 ^ i) < 2 ^ a := sum_two_pow_lt s a ha
    have hins : (insert a s).sum (fun i => 2 ^ i) = 2 ^ a * 1 + s.sum (fun i => 2 ^ i) := by
      rw [Finset.sum_insert ha', Nat.mul_one]
    rw [hins, Nat.testBit_two_pow_mul_add 1 hb j]
    split_ifs with hj
    · rw [ih]
      constructor
      · intro h; exact Finset.mem_insert_of_mem h
      · intro h
        rcases Finset.mem_insert.mp h with h1 | h1
        · omega
        · exact h1
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro h0
        have hja : j = a := by omega
        rw [hja]
        exact Finset.mem_insert_self a s
      · intro h
        rcases Finset.mem_insert.mp h with h1 | h1
        · omega
        · exact absurd (ha j h1) hj

/-- A sum of `P.card` terms `2^(w*i)` is `P.card` modulo `2^w - 1`. -/
theorem sum_mod_card (P : Finset Nat) (w : Nat) (hw : 2 ≤ w) :
    (P.sum (fun i => 2 ^ (w * i))) % (2 ^ w - 1) = P.card % (2 ^ w - 1) := by
  have hm1 : 1 < 2 ^ w - 1 := by
    have h4 : 4 ≤ 2 ^ w := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mod, ih]
    have hterm : 2 ^ (w * a) % (2 ^ w - 1) = 1 := by
      have hcong : (2 ^ w) ^ a ≡ 1 ^ a [MOD 2 ^ w - 1] := by
        apply Nat.ModEq.pow
        rw [Nat.ModEq]
        have hbase : (2 : Nat) ^ w = (2 ^ w - 1) + 1 := by omega
        nth_rw 1 [hbase]
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      rw [one_pow, Nat.ModEq, Nat.mod_eq_of_lt hm1] at hcong
      rw [Nat.pow_mul]
      exact hcong
    rw [hterm, Nat.add_comm 1 ((s.card) % (2 ^ w - 1)), Nat.mod_add_mod]

/-! ### The survivor vector is the prime-indicator sum -/

theorem surv_eq_sum (n : Nat) :
    surv n = ((primeList n).toFinset.image (fun i => width n * i)).sum (fun j => 2 ^ j) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [sum_two_pow_testBit]
  constructor
  · intro hbit
    have hc := (surv_testBit n j).mp hbit
    obtain ⟨i, hi2, hin, hji⟩ := (cand_testBit n j).mp hc.1
    have hbit' : (surv n).testBit (width n * i) = true := by rw [← hji]; exact hbit
    exact Finset.mem_image.mpr ⟨i,
      List.mem_toFinset.mpr (mem_primeList.mpr ⟨hin, (surv_iff_prime n i hi2 hin).mp hbit'⟩),
      hji.symm⟩
  · intro hmem
    obtain ⟨i, hi, hji⟩ := Finset.mem_image.mp hmem
    have hi' : i ∈ primeList n := List.mem_toFinset.mp hi
    have hpair : i ≤ n ∧ Nat.Prime i := mem_primeList.mp hi'
    rw [← hji]
    exact (surv_iff_prime n i hpair.2.two_le hpair.1).mpr hpair.2

/-! ### Main theorem -/

theorem impl_correct : ∀ n, impl n = primeCountSpec n := by
  intro n
  have hw := width_pos n
  have hinj : ∀ a b : Nat, width n * a = width n * b → a = b :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hw h
  have hcard : (primeList n).length < 2 ^ width n - 1 := by
    have h1 : (primeList n).length ≤ n + 1 := by
      have h2 : (primeList n).length ≤ (List.range (n + 1)).length := by
        unfold primeList
        exact List.length_filter_le _ _
      simpa using h2
    have h3 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by
      have := lt_two_pow_log2_succ n; omega
    have h4 : 2 ^ (Nat.log2 n + 1) < 2 ^ width n - 1 := by
      have hpow : 2 ^ width n = 2 ^ (Nat.log2 n + 1) * 2 := by
        rw [show width n = Nat.log2 n + 1 + 1 by unfold width; omega, Nat.pow_succ]
      have hge : 2 ≤ 2 ^ (Nat.log2 n + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have hmod : (1 <<< width n) - 1 = 2 ^ width n - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [impl, surv_eq_sum, hmod]
  rw [Finset.sum_image (fun a _ b _ h => hinj a b h)]
  rw [sum_mod_card _ _ (by unfold width; omega)]
  rw [List.toFinset_card_of_nodup (primeList_nodup n)]
  rw [Nat.mod_eq_of_lt hcard]
  exact primeList_length n

end Submission
