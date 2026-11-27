import Spec

/-!
# Prime counting by a fused wheel sieve on packed natural-number masks

`impl n` counts the primes at most `n` with a few dozen kernel primitive
operations on `Nat`.

* A stride `S = 16 * k` (with `k = n / 65534 + 1`) packs one number per `S` bits:
  number `j` occupies bit `S * j`.  Because every mask has at most one bit per
  slot and `2 ^ S - 1 > n + 1`, folding the `S`-bit digits of a mask with `%`
  counts its set slots (the repunit trick).
* The candidate mask keeps the slots coprime to `30` (not divisible by 2, 3, 5):
  `geo S n` minus the geometric multiples of 2, 3 and 5.
* Composite candidates are struck by the geometric multiple masks of the eight
  residues `7, 11, 13, 17, 19, 23, 29, 31` modulo `30` that are at most `√n`.
* All strikes are fused by `|||` *before* the single counting modulo.
* The multiples of `2`, `3` and `5` start two periods late, so the three small
  primes survive without `baseMask` and without the second set difference; the
  two extra periods reach above `n`, where the candidate mask has no slot.

Every step reduces in the kernel: only `Nat` primitives and structural
recursion are used, and every mask is a mathematical residue predicate.
-/

namespace Submission

open Finset

set_option maxHeartbeats 4000000

/-! ## The computation -/

/-- Bit `k * i` is set exactly for `0 ≤ i ≤ m`: the mask of `{k * i | i ≤ m}`. -/
def geo (k m : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul k (Nat.add m 1))) 1)
    (Nat.sub (Nat.shiftLeft 1 k) 1)

theorem shiftLeft_one (e : Nat) : Nat.shiftLeft 1 e = 2 ^ e := by
  show (1 : Nat) <<< e = 2 ^ e
  rw [Nat.one_shiftLeft]

theorem geo_form (k m : Nat) : geo k m = (2 ^ (k * (m + 1)) - 1) / (2 ^ k - 1) := by
  simp only [geo, shiftLeft_one]
  rfl

/-- Slots of `y` removed from `x`; used only when the slots of `y` are slots of `x`. -/
def sdiff (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

/-- Strike the proper multiples of `d`, i.e. the slots `d * i` for `2 ≤ i ≤ n / d`. -/
def strike (n S d : Nat) (acc : Nat) : Nat :=
  let s := Nat.mul S d
  let p := Nat.shiftLeft 1 s
  Nat.lor acc (sdiff (geo s (Nat.div n d)) p)

/-- The eight residues coprime to `30` inside one wheel period. -/
def strikeBlock (n S q : Nat) (acc : Nat) : Nat :=
  let b := Nat.mul 30 q
  strike n S (Nat.add b 31) <| strike n S (Nat.add b 29) <| strike n S (Nat.add b 23) <|
  strike n S (Nat.add b 19) <| strike n S (Nat.add b 17) <| strike n S (Nat.add b 13) <|
  strike n S (Nat.add b 11) <| strike n S (Nat.add b 7) acc

/-- The smallest divisor of wheel period `q`. -/
def periodStart (q : Nat) : Nat := Nat.add (Nat.mul 30 q) 7

/-- Walk the wheel periods whose smallest divisor is at most `√n`. -/
def strikeAll (n S q : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | f + 1, acc =>
    if Nat.ble (Nat.mul (periodStart q) (periodStart q)) n then
      strikeAll n S (Nat.add q 1) f (strikeBlock n S q acc)
    else acc

/-- Slots coprime to `30` (not divisible by 2, 3 or 5), truncated to `0..n`. -/
def wheel (n S : Nat) : Nat :=
  let units := geo S n
  let m2 := geo (S * 2) (n / 2)
  let m3 := geo (S * 3) (n / 3)
  let m5 := geo (S * 5) (n / 5)
  sdiff units (Nat.lor (Nat.lor m2 m3) m5)

/-- The packed mask of the three small primes. -/
def baseMask (S : Nat) : Nat := 2 ^ (S * 2) + 2 ^ (S * 3) + 2 ^ (S * 5)

/-- The candidate mask: the slots coprime to `30` together with `2`, `3` and `5`.
Each multiple mask starts two periods late, so the slots `2`, `3` and `5` are never
removed and the second set difference is unnecessary. -/
def cand (n S : Nat) : Nat :=
  let m2 := Nat.shiftLeft (geo (S * 2) (n / 2)) (S * 4)
  let m3 := Nat.shiftLeft (geo (S * 3) (n / 3)) (S * 6)
  let m5 := Nat.shiftLeft (geo (S * 5) (n / 5)) (S * 10)
  sdiff (geo S n) (Nat.lor (Nat.lor m2 m3) m5)

/-- The number of primes at most `n`. -/
def impl (n : Nat) : Nat :=
  let k := n / 65534 + 1
  let S := 16 * k
  let strikes := Nat.lor 1 (strikeAll n S 0 (n / 30 + 1) 0)
  let surv := sdiff (cand n S) strikes
  (surv % (Nat.shiftLeft 1 S - 1)) - 1

/-! ## Packed masks -/

/-- The packed mask of a finite set of slots: bit `S * j` is set for `j ∈ T`. -/
def blk (S : Nat) (T : Finset Nat) : Nat := ∑ j ∈ T, 2 ^ (S * j)

theorem blk_empty (S : Nat) : blk S ∅ = 0 := by simp [blk]

theorem blk_insert {S : Nat} {T : Finset Nat} {a : Nat} (h : a ∉ T) :
    blk S (insert a T) = 2 ^ (S * a) + blk S T := by
  simp [blk, sum_insert h]

/-- Every slot power is a power of `2 ^ S`. -/
theorem blk_pow (S : Nat) (T : Finset Nat) : blk S T = ∑ j ∈ T, (2 ^ S) ^ j := by
  simp only [blk, Nat.pow_mul]

/-- Geometric series: `∑ i<n, x^i` times `x - 1` is `x^n - 1`. -/
theorem geom_mul (x : Nat) (hx : 1 ≤ x) (n : Nat) :
    (∑ i ∈ range n, x ^ i) * (x - 1) = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.pow_succ, add_mul, ih, Nat.mul_sub_left_distrib, Nat.mul_one]
    have h1 : 1 ≤ x ^ n := Nat.one_le_pow n x (by omega)
    have hyx : x ^ n ≤ x ^ n * x := Nat.le_mul_of_pos_right _ hx
    omega

/-- A packed mask whose slots are below `a` fits in `2 ^ (S * a)`. -/
theorem blk_lt {S : Nat} (hS : 0 < S) :
    ∀ (T : Finset Nat) (a : Nat), (∀ j ∈ T, j < a) → blk S T < 2 ^ (S * a) := by
  intro T
  refine Finset.induction_on_max T ?_ ?_
  · intro a _
    rw [blk_empty]
    exact Nat.two_pow_pos _
  · intro a s ha ih b hb
    have hab : a < b := hb a (mem_insert_self a s)
    have hlt : blk S s < 2 ^ (S * a) := ih a fun x hx => ha x hx
    have hnot : a ∉ s := fun h => absurd (ha a h) (Nat.lt_irrefl a)
    rw [blk_insert hnot]
    have h2 : 2 ^ (S * a) + 2 ^ (S * a) = 2 ^ (S * a + 1) := by
      rw [← two_mul, Nat.mul_comm, ← Nat.pow_succ]
    have h3 : S * a + 1 ≤ S * b := by
      have h4 : S * (a + 1) ≤ S * b := Nat.mul_le_mul_left S hab
      have h5 : S * (a + 1) = S * a + S := by ring
      omega
    calc 2 ^ (S * a) + blk S s < 2 ^ (S * a) + 2 ^ (S * a) := Nat.add_lt_add_left hlt _
      _ = 2 ^ (S * a + 1) := h2
      _ ≤ 2 ^ (S * b) := Nat.pow_le_pow_right (by norm_num) h3

/-- `testBit` of the number `1`. -/
theorem one_testBit (k : Nat) : (1 : Nat).testBit k = decide (k = 0) := by
  rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  cases k <;> simp

/-- Slots of a packed mask, read off by `testBit`. -/
theorem blk_testBit {S : Nat} (hS : 0 < S) :
    ∀ (T : Finset Nat) (i : Nat), (blk S T).testBit i = true ↔ ∃ j ∈ T, i = S * j := by
  intro T
  refine Finset.induction_on_max T ?_ ?_
  · intro i
    rw [blk_empty, Nat.zero_testBit]
    simp
  · intro a s ha ih i
    have hnot : a ∉ s := fun h => absurd (ha a h) (Nat.lt_irrefl a)
    have hlt : blk S s < 2 ^ (S * a) := blk_lt hS s a (fun x hx => ha x hx)
    rw [blk_insert hnot]
    have key := Nat.testBit_two_pow_mul_add (a := 1) (b := blk S s) (i := S * a) hlt i
    rw [Nat.mul_one] at key
    rw [key]
    by_cases hi : i < S * a
    · rw [if_pos hi, ih i]
      constructor
      · rintro ⟨j, hj, hji⟩
        exact ⟨j, mem_insert_of_mem hj, hji⟩
      · rintro ⟨j, hj, hji⟩
        rcases mem_insert.mp hj with rfl | hj
        · exfalso; omega
        · exact ⟨j, hj, hji⟩
    · rw [if_neg hi, one_testBit, decide_eq_true_eq]
      have hge : S * a ≤ i := Nat.le_of_not_lt hi
      constructor
      · intro h
        exact ⟨a, mem_insert_self a s, by omega⟩
      · rintro ⟨j, hj, hji⟩
        rcases mem_insert.mp hj with rfl | hj
        · omega
        · exfalso
          have hh : S * j < S * a := Nat.mul_lt_mul_of_pos_left (ha j hj) hS
          omega

/-- Sliding the stride by a factor `m` scales the slot labels. -/
theorem blk_mul {S m : Nat} (hm : 0 < m) (T : Finset Nat) :
    blk (m * S) T = blk S (T.image (fun j => m * j)) := by
  rw [blk_pow, blk_pow]
  rw [sum_image (g := fun j => m * j) (f := fun j => (2 ^ S) ^ j)
    (fun x _ y _ hxy => Nat.mul_left_cancel hm hxy)]
  refine sum_congr rfl fun j _ => ?_
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  congr 1
  ring

theorem blk_mul' {S d : Nat} (hd : 0 < d) (T : Finset Nat) :
    blk (S * d) T = blk S (T.image (fun j => d * j)) := by
  rw [Nat.mul_comm S d, blk_mul hd]

/-- `geo` is the packed mask of `{k*i | i ≤ m}`. -/
theorem geo_eq_blk {k m : Nat} (hk : 0 < k) :
    geo k m = blk k (range (m + 1)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hpos : 0 < 2 ^ k - 1 := by
    have h2 : 1 < 2 ^ k := by
      calc (1 : Nat) = 2 ^ 0 := rfl
      _ < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hk
    omega
  have hsum := geom_mul (2 ^ k) h1 (m + 1)
  have key : 2 ^ (k * (m + 1)) = (2 ^ k) ^ (m + 1) := Nat.pow_mul 2 k (m + 1)
  rw [geo_form, key, ← hsum, Nat.mul_div_cancel _ hpos, blk_pow]

/-- `testBit` of a disjunction of masks. -/
theorem lor_testBit (x y j : Nat) :
    Nat.testBit (Nat.lor x y) j = (Nat.testBit x j || Nat.testBit y j) :=
  Nat.testBit_bitwise (f := fun a b => a || b) (by rfl) x y j

/-- `testBit` of a conjunction of masks. -/
theorem land_testBit (x y j : Nat) :
    Nat.testBit (Nat.land x y) j = (Nat.testBit x j && Nat.testBit y j) :=
  Nat.testBit_bitwise (f := fun a b => a && b) (by rfl) x y j

/-- Union of packed masks. -/
theorem blk_lor {S : Nat} (hS : 0 < S) (A B : Finset Nat) :
    Nat.lor (blk S A) (blk S B) = blk S (A ∪ B) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [lor_testBit, Bool.eq_iff_iff, Bool.or_eq_true]
  simp only [blk_testBit hS]
  constructor
  · rintro (⟨j, hj, hji⟩ | ⟨j, hj, hji⟩)
    · exact ⟨j, mem_union_left _ hj, hji⟩
    · exact ⟨j, mem_union_right _ hj, hji⟩
  · rintro ⟨j, hj, hji⟩
    rcases mem_union.mp hj with h | h
    · exact Or.inl ⟨j, h, hji⟩
    · exact Or.inr ⟨j, h, hji⟩

/-- Intersection of packed masks. -/
theorem blk_land {S : Nat} (hS : 0 < S) (A B : Finset Nat) :
    Nat.land (blk S A) (blk S B) = blk S (A ∩ B) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [land_testBit, Bool.eq_iff_iff, Bool.and_eq_true]
  simp only [blk_testBit hS]
  constructor
  · rintro ⟨⟨j, hj, hji⟩, k, hk, hki⟩
    have hjk : j = k := Nat.mul_left_cancel hS (by omega)
    exact ⟨j, mem_inter.mpr ⟨hj, hjk ▸ hk⟩, hji⟩
  · rintro ⟨j, hj, hji⟩
    exact ⟨⟨j, (mem_inter.mp hj).1, hji⟩, j, (mem_inter.mp hj).2, hji⟩

/-- `sdiff` clears exactly the slots of the second mask. -/
theorem sdiff_testBit (x y i : Nat) :
    (sdiff x y).testBit i = (x.testBit i && !(y.testBit i)) := by
  show Nat.testBit (Nat.xor x (Nat.land x y)) i = (Nat.testBit x i && !(Nat.testBit y i))
  rw [show Nat.testBit (Nat.xor x (Nat.land x y)) i
      = (Nat.testBit x i ^^ Nat.testBit (Nat.land x y) i) from Nat.testBit_xor x _ i]
  rw [land_testBit]
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> rfl

/-- The `false` form of the slot description. -/
theorem blk_testBit_false {S : Nat} (hS : 0 < S) (T : Finset Nat) (i : Nat) :
    (blk S T).testBit i = false ↔ ¬∃ j ∈ T, i = S * j := by
  constructor
  · intro h hw
    have := (blk_testBit hS T i).mpr hw
    rw [this] at h
    exact Bool.noConfusion h
  · intro h
    cases hb : (blk S T).testBit i with
    | false => rfl
    | true => exact absurd ((blk_testBit hS T i).mp hb) h

/-- Set difference of packed masks. -/
theorem blk_sdiff {S : Nat} (hS : 0 < S) (A B : Finset Nat) :
    sdiff (blk S A) (blk S B) = blk S (A \ B) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [sdiff_testBit, Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true']
  simp only [blk_testBit hS, blk_testBit_false hS]
  constructor
  · rintro ⟨⟨j, hj, hji⟩, hno⟩
    exact ⟨j, mem_sdiff.mpr ⟨hj, fun hB => hno ⟨j, hB, hji⟩⟩, hji⟩
  · rintro ⟨j, hj, hji⟩
    refine ⟨⟨j, (mem_sdiff.mp hj).1, hji⟩, ?_⟩
    rintro ⟨k, hk, hki⟩
    have hjk : j = k := Nat.mul_left_cancel hS (by omega)
    exact (mem_sdiff.mp hj).2 (hjk ▸ hk)


/-! ## The mask of a single slot -/

theorem blk_singleton (S d : Nat) : blk S {d} = 2 ^ (S * d) := by
  simp [blk]

/-- Shifting a packed mask by `S * k` adds `k` to every slot label. -/
theorem blk_mul_pow {S : Nat} (T : Finset Nat) (k : Nat) :
    blk S T * 2 ^ (S * k) = blk S (T.image (fun a => a + k)) := by
  rw [blk, Finset.sum_mul, blk,
    Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.mul_add, Nat.pow_add]

/-- Shifting a packed mask by `S * k` adds `k` to every slot label. -/
theorem blk_shift {S : Nat} (T : Finset Nat) (k : Nat) :
    Nat.shiftLeft (blk S T) (S * k) = blk S (T.image (fun a => a + k)) := by
  rw [show Nat.shiftLeft (blk S T) (S * k) = blk S T * 2 ^ (S * k) from Nat.shiftLeft_eq _ _]
  exact blk_mul_pow T k

/-- The packed mask of the proper multiples of `p` in `0..n`: the geometric mask of
`p` starts two periods late, which drops exactly the slots `0` and `p`. -/
theorem geo_proper {p n S : Nat} (hp : 0 < p) (hS : 0 < S) :
    Nat.shiftLeft (geo (S * p) (n / p)) (S * (2 * p))
      = blk S ((range (n / p + 1)).image (fun i => p * (i + 2))) := by
  have hfun : ((fun a => a + 2 * p) ∘ fun i => p * i) = (fun i => p * (i + 2)) := by
    funext i
    simp only [Function.comp_apply]
    ring
  rw [geo_eq_blk (Nat.mul_pos hS hp), blk_mul' hp, blk_shift, Finset.image_image, hfun]

/-- `1` is the mask of slot `0`, so adding it adds slot `0`. -/
theorem lor_one_blk {S : Nat} (hS : 0 < S) (A : Finset Nat) :
    Nat.lor 1 (blk S A) = blk S (insert 0 A) := by
  rw [show (1 : Nat) = blk S {0} from by simp [blk], blk_lor hS {0} A]
  congr 1

/-- Slot `0`, present on both sides, cancels from a set difference. -/
theorem zero_insert_sdiff {T A : Finset Nat} (h0 : 0 ∉ T) :
    ({0} ∪ T) \ insert 0 A = T \ A := by
  ext j
  by_cases hj : j = 0
  · subst hj
    exact iff_of_false (fun h => (mem_sdiff.mp h).2 (mem_insert_self 0 A))
      (fun h => h0 (mem_sdiff.mp h).1)
  · simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, hj, false_or]

/-! ## The candidate (wheel) mask -/

/-- The multiples of `m` that are at most `n`. -/
def multSet (m n : Nat) : Finset Nat := (range (n + 1)).filter (fun j => m ∣ j)

/-- The slots coprime to `30`, truncated to `0..n`. -/
def candSet (n : Nat) : Finset Nat :=
  (range (n + 1)).filter (fun j => ¬ 2 ∣ j ∧ ¬ 3 ∣ j ∧ ¬ 5 ∣ j)

theorem image_mul_range {m n : Nat} (hm : 0 < m) :
    (range (n / m + 1)).image (fun i => m * i) = multSet m n := by
  ext j
  simp only [mem_image, multSet, mem_filter, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h2 : m * (n / m) ≤ n := Nat.mul_div_le n m
    have h3 : m * i ≤ m * (n / m) := Nat.mul_le_mul_left m (by omega)
    exact ⟨by omega, dvd_mul_right m i⟩
  · rintro ⟨hj, ⟨i, rfl⟩⟩
    refine ⟨i, ?_, rfl⟩
    have h2 : i * m ≤ n := by rw [Nat.mul_comm]; omega
    have h3 : i ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr h2
    omega

theorem geo_eq_multSet {m n S : Nat} (hm : 0 < m) (hS : 0 < S) :
    geo (m * S) (n / m) = blk S (multSet m n) := by
  rw [geo_eq_blk (Nat.mul_pos hm hS), blk_mul hm, image_mul_range hm]

theorem wheel_eq {n S : Nat} (hS : 0 < S) : wheel n S = blk S (candSet n) := by
  have h2 : geo (S * 2) (n / 2) = blk S (multSet 2 n) := by
    rw [Nat.mul_comm S 2]
    exact geo_eq_multSet (by norm_num) hS
  have h3 : geo (S * 3) (n / 3) = blk S (multSet 3 n) := by
    rw [Nat.mul_comm S 3]
    exact geo_eq_multSet (by norm_num) hS
  have h5 : geo (S * 5) (n / 5) = blk S (multSet 5 n) := by
    rw [Nat.mul_comm S 5]
    exact geo_eq_multSet (by norm_num) hS
  simp only [wheel, h2, h3, h5, geo_eq_blk hS]
  rw [blk_lor hS, blk_lor hS, blk_sdiff hS]
  congr 1
  ext j
  simp only [candSet, multSet, mem_filter, mem_range, mem_sdiff, mem_union]
  tauto

/-! ## Counting the set slots of a packed mask -/

theorem blk_mod {S : Nat} (hS : 2 ≤ S) (T : Finset Nat) (hT : T.card < 2 ^ S - 1) :
    blk S T % (2 ^ S - 1) = T.card := by
  have h4 : 4 ≤ 2 ^ S := by
    calc (4 : Nat) = 2 ^ 2 := rfl
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS
  have h1lt : 1 < 2 ^ S - 1 := by omega
  have hone : ∀ j : Nat, 2 ^ (S * j) % (2 ^ S - 1) = 1 % (2 ^ S - 1) := by
    intro j
    have h : (2 : Nat) ^ S % (2 ^ S - 1) = 1 := by
      rw [Nat.mod_eq_sub_mod (by omega : 2 ^ S - 1 ≤ 2 ^ S)]
      rw [show 2 ^ S - (2 ^ S - 1) = 1 from by omega, Nat.mod_eq_of_lt h1lt]
    rw [Nat.pow_mul, Nat.pow_mod, h, Nat.mod_eq_of_lt h1lt, one_pow]
    rw [Nat.mod_eq_of_lt h1lt]
  have key : ∀ U : Finset Nat, (∑ j ∈ U, 2 ^ (S * j)) % (2 ^ S - 1) = U.card % (2 ^ S - 1) := by
    intro U
    induction U using Finset.induction with
    | empty => simp
    | insert a u ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha, Nat.add_mod, Nat.add_mod, ih, hone a]
      simp [Nat.add_comm]
  simp only [blk]
  rw [key T, Nat.mod_eq_of_lt hT]

/-! ## The strike masks -/

/-- The eight residues coprime to `30` in one wheel period. -/
def residues : Finset Nat := {7, 11, 13, 17, 19, 23, 29, 31}

/-- The slots struck by the proper multiples of `d` (plus slot `0`). -/
def strikeSet (n d : Nat) : Finset Nat :=
  (range (Nat.add (Nat.div n d) 1)).image (fun i => d * i) \ {d}

/-- `d` is a divisor whose mask the sieve is required to apply. -/
def needed (n d : Nat) : Prop :=
  7 ≤ d ∧ ¬ 2 ∣ d ∧ ¬ 3 ∣ d ∧ ¬ 5 ∣ d ∧ d * d ≤ n

theorem strike_spec {n S d : Nat} (hS : 0 < S) (hd : 0 < d) (A : Finset Nat) :
    strike n S d (blk S A) = blk S (A ∪ strikeSet n d) := by
  have hblk : geo (Nat.mul S d) (Nat.div n d)
      = blk S ((range (Nat.add (Nat.div n d) 1)).image (fun i => d * i)) := by
    rw [show Nat.mul S d = S * d from rfl, show Nat.div n d = n / d from rfl,
      geo_eq_blk (Nat.mul_pos hS hd), blk_mul' hd]
  have hp : Nat.shiftLeft 1 (Nat.mul S d) = blk S {d} := by
    rw [show Nat.mul S d = S * d from rfl, shiftLeft_one]
    exact (blk_singleton S d).symm
  simp only [strike, hblk, hp, strikeSet]
  rw [blk_sdiff hS, blk_lor hS]


/-! ## The strike loop -/

/-- Every needed divisor whose mask could still appear is already applied. -/
def Cov (n q : Nat) (A : Finset Nat) : Prop :=
  ∀ d, needed n d → d < periodStart q → strikeSet n d ⊆ A

/-- Every struck slot is `0` or has a proper divisor at least `2`, so it is not a prime. -/
def Harmless (A : Finset Nat) : Prop :=
  ∀ j ∈ A, j = 0 ∨ ∃ e, 2 ≤ e ∧ e ∣ j ∧ e < j

theorem Harmless_union {A B : Finset Nat} (hA : Harmless A) (hB : Harmless B) :
    Harmless (A ∪ B) := by
  intro j hj
  rcases mem_union.mp hj with h | h
  · exact hA j h
  · exact hB j h

theorem Harmless_empty : Harmless (∅ : Finset Nat) := by
  intro j hj
  simp at hj

theorem Harmless_mono {A B : Finset Nat} (h : Harmless B) (hAB : A ⊆ B) : Harmless A :=
  fun j hj => h j (hAB hj)

theorem strikeSet_harmless {n d : Nat} (hd : 2 ≤ d) : Harmless (strikeSet n d) := by
  intro j hj
  simp only [strikeSet, mem_sdiff, mem_image, mem_range, mem_singleton] at hj
  obtain ⟨⟨i, -, rfl⟩, hne⟩ := hj
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact Or.inl rfl
  · right
    have hi1 : 1 < i := by
      rcases Nat.lt_or_ge 1 i with h | h
      · exact h
      · exfalso
        have h1 : i = 1 := by omega
        rw [h1, Nat.mul_one] at hne
        exact hne rfl
    refine ⟨d, hd, dvd_mul_right d i, ?_⟩
    have hlt : d * 1 < d * i := Nat.mul_lt_mul_of_pos_left hi1 (by omega)
    rw [Nat.mul_one] at hlt
    exact hlt

/-- Every wheel period strikes its eight residues. -/
def blockList : List Nat := [31, 29, 23, 19, 17, 13, 11, 7]

/-- The slots struck by all eight residues of period `q`, in the order applied. -/
def blockSet (n q : Nat) : Finset Nat :=
  ((((((strikeSet n (Nat.add (Nat.mul 30 q) 7) ∪ strikeSet n (Nat.add (Nat.mul 30 q) 11)) ∪
    strikeSet n (Nat.add (Nat.mul 30 q) 13)) ∪ strikeSet n (Nat.add (Nat.mul 30 q) 17)) ∪
    strikeSet n (Nat.add (Nat.mul 30 q) 19)) ∪ strikeSet n (Nat.add (Nat.mul 30 q) 23)) ∪
    strikeSet n (Nat.add (Nat.mul 30 q) 29)) ∪ strikeSet n (Nat.add (Nat.mul 30 q) 31)

theorem blockSet_harmless {n q : Nat} : Harmless (blockSet n q) := by
  intro j hj
  simp only [blockSet, mem_union] at hj
  rcases hj with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact strikeSet_harmless (show 2 ≤ 30 * q + 7 by omega) j h
  · exact strikeSet_harmless (show 2 ≤ 30 * q + 11 by omega) j h
  · exact strikeSet_harmless (show 2 ≤ 30 * q + 13 by omega) j h
  · exact strikeSet_harmless (show 2 ≤ 30 * q + 17 by omega) j h
  · exact strikeSet_harmless (show 2 ≤ 30 * q + 19 by omega) j h
  · exact strikeSet_harmless (show 2 ≤ 30 * q + 23 by omega) j h
  · exact strikeSet_harmless (show 2 ≤ 30 * q + 29 by omega) j h
  · exact strikeSet_harmless (show 2 ≤ 30 * q + 31 by omega) j h

theorem strikeBlock_spec {n S q : Nat} (hS : 0 < S) (A : Finset Nat) :
    strikeBlock n S q (blk S A) = blk S (A ∪ blockSet n q) := by
  simp only [strikeBlock, blockSet]
  rw [strike_spec (A := A) (d := Nat.add (Nat.mul 30 q) 7) hS (by show 0 < 30 * q + 7; omega),
    strike_spec (A := _) (d := Nat.add (Nat.mul 30 q) 11) hS (by show 0 < 30 * q + 11; omega),
    strike_spec (A := _) (d := Nat.add (Nat.mul 30 q) 13) hS (by show 0 < 30 * q + 13; omega),
    strike_spec (A := _) (d := Nat.add (Nat.mul 30 q) 17) hS (by show 0 < 30 * q + 17; omega),
    strike_spec (A := _) (d := Nat.add (Nat.mul 30 q) 19) hS (by show 0 < 30 * q + 19; omega),
    strike_spec (A := _) (d := Nat.add (Nat.mul 30 q) 23) hS (by show 0 < 30 * q + 23; omega),
    strike_spec (A := _) (d := Nat.add (Nat.mul 30 q) 29) hS (by show 0 < 30 * q + 29; omega),
    strike_spec (A := _) (d := Nat.add (Nat.mul 30 q) 31) hS (by show 0 < 30 * q + 31; omega)]
  congr 1
  simp only [Finset.union_assoc]

theorem residues_aux :
    ∀ r ∈ Finset.range 37, 7 ≤ r → ¬ 2 ∣ r → ¬ 3 ∣ r → ¬ 5 ∣ r →
      r ∈ ({31, 29, 23, 19, 17, 13, 11, 7} : Finset Nat) := by
  decide

theorem small_aux :
    ∀ d ∈ Finset.range 7, ¬ 2 ∣ d → ¬ 3 ∣ d → ¬ 5 ∣ d → d = 0 ∨ d = 1 := by
  decide

theorem prime_small_aux :
    ∀ p ∈ Finset.range 7, Nat.Prime p → p ∈ ({2, 3, 5} : Finset Nat) := by
  decide

theorem residues_mem {n d q : Nat} (hd : needed n d) (h1 : 30 * q + 7 ≤ d)
    (h2 : d < 30 * (q + 1) + 7) : d - 30 * q ∈ ({31, 29, 23, 19, 17, 13, 11, 7} : Finset Nat) := by
  have hd7 : 7 ≤ d := hd.1
  have h2d : ¬ 2 ∣ d := hd.2.1
  have h3d : ¬ 3 ∣ d := hd.2.2.1
  have h5d : ¬ 5 ∣ d := hd.2.2.2.1
  set r := d - 30 * q with hr
  have hdr : d = 30 * q + r := by omega
  have hr7 : 7 ≤ r := by omega
  have hr37 : r < 37 := by omega
  refine residues_aux r ?_ hr7 ?_ ?_ ?_
  · simpa using hr37
  · rintro ⟨k, hk⟩
    exact h2d ⟨15 * q + k, by rw [hdr, hk]; ring⟩
  · rintro ⟨k, hk⟩
    exact h3d ⟨10 * q + k, by rw [hdr, hk]; ring⟩
  · rintro ⟨k, hk⟩
    exact h5d ⟨6 * q + k, by rw [hdr, hk]; ring⟩

theorem step_subset {n q r : Nat} (h7 : 7 ≤ r) (h37 : r < 37) (h2 : ¬ 2 ∣ r)
    (h3 : ¬ 3 ∣ r) (h5 : ¬ 5 ∣ r) : strikeSet n (30 * q + r) ⊆ blockSet n q := by
  have hr := residues_aux r (by simpa using h37) h7 h2 h3 h5
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inr hj
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inl (Or.inr hj)
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inl (Or.inl (Or.inr hj))
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inl (Or.inl (Or.inl (Or.inr hj)))
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hj))))
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hj)))))
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hj))))))
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hj)))))))

theorem strikeSet_mono_needed {n q d : Nat} (hd : needed n d) (h1 : 30 * q + 7 ≤ d)
    (h2 : d < 30 * (q + 1) + 7) : strikeSet n d ⊆ blockSet n q := by
  have hd7 : 7 ≤ d := hd.1
  have h2d : ¬ 2 ∣ d := hd.2.1
  have h3d : ¬ 3 ∣ d := hd.2.2.1
  have h5d : ¬ 5 ∣ d := hd.2.2.2.1
  set r := d - 30 * q with hr
  have hdr : d = 30 * q + r := by omega
  have hr7 : 7 ≤ r := by omega
  have hr37 : r < 37 := by omega
  have h2r : ¬ 2 ∣ r := fun hc =>
    h2d (hdr ▸ dvd_add (show 2 ∣ 30 * q from ⟨15 * q, by ring⟩) hc)
  have h3r : ¬ 3 ∣ r := fun hc =>
    h3d (hdr ▸ dvd_add (show 3 ∣ 30 * q from ⟨10 * q, by ring⟩) hc)
  have h5r : ¬ 5 ∣ r := fun hc =>
    h5d (hdr ▸ dvd_add (show 5 ∣ 30 * q from ⟨6 * q, by ring⟩) hc)
  rw [hdr]
  exact step_subset hr7 hr37 h2r h3r h5r

theorem strikeAll_spec {n S : Nat} (hS : 0 < S) :
    ∀ (fuel q : Nat) (A : Finset Nat), Harmless A → Cov n q A →
      ∃ A', strikeAll n S q fuel (blk S A) = blk S A' ∧ Harmless A' ∧
        (∀ d, needed n d → d < 30 * (q + fuel) + 7 → strikeSet n d ⊆ A')
  | 0, q, A, hH, hC => by
    refine ⟨A, rfl, hH, ?_⟩
    intro d hd hlt
    exact hC d hd (by show d < 30 * q + 7; omega)
  | fuel + 1, q, A, hH, hC => by
    by_cases hg : Nat.mul (periodStart q) (periodStart q) ≤ n
    · rw [strikeAll, if_pos (by simpa using hg), strikeBlock_spec hS]
      have hH' : Harmless (A ∪ blockSet n q) := Harmless_union hH blockSet_harmless
      have hC' : Cov n (q + 1) (A ∪ blockSet n q) := by
        intro d hd hlt
        rcases Nat.lt_or_ge d (periodStart q) with h | h
        · exact Subset.trans (hC d hd h) (subset_union_left)
        · refine Subset.trans (strikeSet_mono_needed hd ?_ ?_) (subset_union_right)
          · unfold periodStart at h
            omega
          · unfold periodStart at hlt
            omega
      obtain ⟨A', heq, hH'', hcov⟩ := strikeAll_spec hS fuel (q + 1) (A ∪ blockSet n q) hH' hC'
      refine ⟨A', heq, hH'', ?_⟩
      intro d hd hlt
      have hq : q + (fuel + 1) = (q + 1) + fuel := by omega
      rw [hq] at hlt
      exact hcov d hd hlt
    · rw [strikeAll, if_neg (by simpa using hg)]
      refine ⟨A, rfl, hH, ?_⟩
      intro d hd hlt
      have hsq : d * d ≤ n := hd.2.2.2.2
      have hb : n < (30 * q + 7) * (30 * q + 7) := by
        have h1 : Nat.mul (periodStart q) (periodStart q) = (30 * q + 7) * (30 * q + 7) := rfl
        rw [h1] at hg
        omega
      have hd7 : d < 30 * q + 7 := by
        rcases Nat.lt_or_ge d (30 * q + 7) with h | h
        · exact h
        · exfalso
          have : (30 * q + 7) * (30 * q + 7) ≤ d * d := Nat.mul_le_mul h h
          omega
      exact hC d hd (by show d < periodStart q; exact hd7)

/-! ## The primes are exactly the surviving slots -/

theorem candSet_mem {n j : Nat} (hj : j ∈ candSet n) :
    j ≤ n ∧ ¬ 2 ∣ j ∧ ¬ 3 ∣ j ∧ ¬ 5 ∣ j := by
  simp only [candSet, mem_filter, mem_range] at hj
  exact ⟨by omega, hj.2⟩

theorem candSet_of {n j : Nat} (h1 : j ≤ n) (h2 : ¬ 2 ∣ j) (h3 : ¬ 3 ∣ j) (h4 : ¬ 5 ∣ j) :
    j ∈ candSet n := by
  simp only [candSet, mem_filter, mem_range]
  exact ⟨by omega, h2, h3, h4⟩

theorem candSet_one {n : Nat} (hn : 1 ≤ n) : 1 ∈ candSet n :=
  candSet_of hn (by norm_num) (by norm_num) (by norm_num)

theorem candSet_ne_zero {n j : Nat} (hj : j ∈ candSet n) : j ≠ 0 := by
  have := (candSet_mem hj).2.1
  intro h
  rw [h] at this
  exact this (dvd_zero 2)

theorem candSet_lower {n j : Nat} (hj : j ∈ candSet n) (h1 : j ≠ 1) : 7 ≤ j := by
  obtain ⟨-, h2, h3, h5⟩ := candSet_mem hj
  have h0 := candSet_ne_zero hj
  rcases Nat.lt_or_ge j 7 with h | h
  · have hj7 : j ∈ Finset.range 7 := by simpa using h
    rcases small_aux j hj7 h2 h3 h5 with rfl | rfl
    · exact absurd rfl h0
    · exact absurd rfl h1
  · exact h

/-- A composite number at least `2` has a divisor `d ≥ 2` with `d * d ≤ n`. -/
theorem exists_dvd_sqrt {j : Nat} (h2 : 2 ≤ j) (hc : ¬ j.Prime) :
    ∃ d, 2 ≤ d ∧ d * d ≤ j ∧ d ∣ j := by
  obtain ⟨m, hmdvd, hm2, hmlt⟩ := (Nat.not_prime_iff_exists_dvd_lt h2).mp hc
  by_cases hsq : m * m ≤ j
  · exact ⟨m, hm2, hsq, hmdvd⟩
  · have hpe : m * (j / m) = j := Nat.mul_div_cancel' hmdvd
    have hlt : j / m < m := by
      have h2' : m * (j / m) < m * m := by rw [hpe]; omega
      exact Nat.lt_of_mul_lt_mul_left h2'
    have hd2 : 2 ≤ j / m := by
      have h3 : m * 1 < m * (j / m) := by rw [Nat.mul_one, hpe]; omega
      exact Nat.lt_of_mul_lt_mul_left h3
    have hdsq : (j / m) * (j / m) ≤ j := by
      have h4 : (j / m) * (j / m) ≤ m * (j / m) := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
      omega
    exact ⟨j / m, hd2, hdsq, ⟨m, by rw [mul_comm, hpe]⟩⟩

theorem strikeSet_spec {n d j : Nat} (hd : 2 ≤ d) (hjd : d ∣ j) (hlt : d < j)
    (hjn : j ≤ n) : j ∈ strikeSet n d := by
  simp only [strikeSet, mem_sdiff, mem_image, mem_range, mem_singleton]
  refine ⟨⟨j / d, ?_, Nat.mul_div_cancel' hjd⟩, ?_⟩
  · have h2 : j / d * d ≤ n := by
      rw [Nat.div_mul_cancel hjd]
      exact hjn
    have h3 : j / d ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr h2
    show j / d < n / d + 1
    omega
  · rintro hje
    omega

theorem not_mem_of_composite {n d j : Nat} {A : Finset Nat} (hd : needed n d)
    (hjd : d ∣ j) (hlt : d < j) (hjn : j ≤ n)
    (hcov : ∀ e, needed n e → strikeSet n e ⊆ A) : j ∈ A :=
  hcov d hd (strikeSet_spec (by have := hd.1; omega) hjd hlt hjn)

/-- A candidate slot that survives the sieve is `1` or a prime. -/
theorem survives {n j : Nat} {A : Finset Nat} (hj : j ∈ candSet n) (hjA : j ∉ A)
    (_hH : Harmless A) (hcov : ∀ e, needed n e → strikeSet n e ⊆ A) :
    j = 1 ∨ j.Prime := by
  rcases eq_or_ne j 1 with h | h
  · exact Or.inl h
  · right
    have hj7 := candSet_lower hj h
    obtain ⟨hjn, h2, h3, h5⟩ := candSet_mem hj
    have h2' : 2 ≤ j := by omega
    by_contra hnp
    obtain ⟨d, hd2, hdsq, hdvd⟩ := exists_dvd_sqrt h2' hnp
    have hnd2 : ¬ 2 ∣ d := fun hc => h2 (dvd_trans hc hdvd)
    have hnd3 : ¬ 3 ∣ d := fun hc => h3 (dvd_trans hc hdvd)
    have hnd5 : ¬ 5 ∣ d := fun hc => h5 (dvd_trans hc hdvd)
    have hd7 : 7 ≤ d := by
      rcases Nat.lt_or_ge d 7 with hh | hh
      · have hd7' : d ∈ Finset.range 7 := by simpa using hh
        rcases small_aux d hd7' hnd2 hnd3 hnd5 with rfl | rfl
        · omega
        · omega
      · exact hh
    have hlt : d < j := by
      rcases Nat.lt_or_ge d j with hh | hh
      · exact hh
      · exfalso
        have h4 : d * d ≤ d * 1 := by rw [Nat.mul_one]; omega
        have hle : d ≤ 1 := Nat.le_of_mul_le_mul_left h4 (by omega)
        omega
    exact hjA (not_mem_of_composite ⟨hd7, hnd2, hnd3, hnd5, by omega⟩ hdvd hlt hjn hcov)

/-- A prime is never struck. -/
theorem prime_not_mem {j : Nat} {A : Finset Nat} (hp : j.Prime) (hH : Harmless A) :
    j ∉ A := by
  intro hj
  rcases hH j hj with h0 | ⟨e, he2, hed, helt⟩
  · have := hp.two_le
    omega
  · have h1 : e = 1 := by
      have h := (hp.dvd_iff_eq (by omega : e ≠ 1)).mp hed
      omega
    omega

/-! ## The candidate mask as a slot set -/

/-- The proper multiples of `p` are exactly the multiples of `p` other than `0` and `p`. -/
theorem proper_iff {p n j : Nat} (hp : 0 < p) (hj : j ≤ n) :
    (∃ i, i < n / p + 1 ∧ p * (i + 2) = j) ↔ p ∣ j ∧ j ≠ 0 ∧ j ≠ p := by
  constructor
  · rintro ⟨i, hi, he⟩
    have hi' : i ≤ n / p := by omega
    refine ⟨⟨i + 2, by rw [he]⟩, ?_, ?_⟩
    · rw [← he]
      exact Nat.mul_ne_zero (by omega) (by omega)
    · rw [← he]
      intro h
      have h1 : i + 2 = 1 := Nat.eq_of_mul_eq_mul_left hp (by rw [h, Nat.mul_one])
      omega
  · rintro ⟨⟨k, hk⟩, h0, hp'⟩
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · rw [Nat.mul_zero] at hk
          exact absurd hk h0
        · rw [Nat.mul_one] at hk
          exact absurd hk hp'
      · exact h
    refine ⟨k - 2, ?_, ?_⟩
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
      calc (k - 2) * p = p * (k - 2) := Nat.mul_comm _ _
        _ ≤ p * k := Nat.mul_le_mul_left p (by omega)
        _ ≤ n := by omega
    · rw [Nat.sub_add_cancel hk2]
      exact hk.symm

theorem cand_eq {n S : Nat} (hS : 0 < S) :
    cand n S = blk S ({0} ∪ candSet n ∪ ({2, 3, 5} ∩ range (n + 1))) := by
  have h2 := geo_proper (p := 2) (n := n) (S := S) (by norm_num) hS
  have h3 := geo_proper (p := 3) (n := n) (S := S) (by norm_num) hS
  have h5 := geo_proper (p := 5) (n := n) (S := S) (by norm_num) hS
  simp only [cand, h2, h3, h5, geo_eq_blk hS]
  rw [blk_lor hS, blk_lor hS, blk_sdiff hS]
  congr 1
  ext j
  simp only [mem_sdiff, mem_union, mem_inter, mem_range, mem_image, mem_singleton,
    mem_insert, candSet, mem_filter]
  constructor
  · rintro ⟨hj, hU⟩
    have hjn : j ≤ n := by omega
    rcases Nat.eq_zero_or_pos j with h0 | hj0
    · exact Or.inl (Or.inl h0)
    by_cases hmem : j = 2 ∨ j = 3 ∨ j = 5
    · exact Or.inr ⟨hmem, hj⟩
    · refine Or.inl (Or.inr ⟨hj, ?_, ?_, ?_⟩)
      · intro hd
        have hh : (2 : Nat) ∣ j ∧ j ≠ 0 ∧ j ≠ 2 := by
          refine ⟨hd, by omega, ?_⟩
          rintro rfl
          exact hmem (Or.inl rfl)
        exact hU (Or.inl (Or.inl ((proper_iff (p := 2) (by norm_num) hjn).mpr hh)))
      · intro hd
        have hh : (3 : Nat) ∣ j ∧ j ≠ 0 ∧ j ≠ 3 := by
          refine ⟨hd, by omega, ?_⟩
          rintro rfl
          exact hmem (Or.inr (Or.inl rfl))
        exact hU (Or.inl (Or.inr ((proper_iff (p := 3) (by norm_num) hjn).mpr hh)))
      · intro hd
        have hh : (5 : Nat) ∣ j ∧ j ≠ 0 ∧ j ≠ 5 := by
          refine ⟨hd, by omega, ?_⟩
          rintro rfl
          exact hmem (Or.inr (Or.inr rfl))
        exact hU (Or.inr ((proper_iff (p := 5) (by norm_num) hjn).mpr hh))
  · rintro ((h0 | ⟨hj, h2d, h3d, h5d⟩) | ⟨hmem, hj⟩)
    · rcases h0 with rfl
      refine ⟨by omega, ?_⟩
      rintro ((h | h) | h)
      · obtain ⟨i, hi, he⟩ := h; omega
      · obtain ⟨i, hi, he⟩ := h; omega
      · obtain ⟨i, hi, he⟩ := h; omega
    · refine ⟨hj, ?_⟩
      rintro ((⟨i, hi, he⟩ | ⟨i, hi, he⟩) | ⟨i, hi, he⟩)
      · exact h2d ((proper_iff (p := 2) (by norm_num) (by omega)).mp ⟨i, hi, he⟩).1
      · exact h3d ((proper_iff (p := 3) (by norm_num) (by omega)).mp ⟨i, hi, he⟩).1
      · exact h5d ((proper_iff (p := 5) (by norm_num) (by omega)).mp ⟨i, hi, he⟩).1
    · rcases hmem with rfl | rfl | rfl
      · refine ⟨by omega, ?_⟩
        rintro ((h | h) | h)
        · obtain ⟨i, hi, he⟩ := h; omega
        · obtain ⟨i, hi, he⟩ := h; omega
        · obtain ⟨i, hi, he⟩ := h; omega
      · refine ⟨by omega, ?_⟩
        rintro ((h | h) | h)
        · obtain ⟨i, hi, he⟩ := h; omega
        · obtain ⟨i, hi, he⟩ := h; omega
        · obtain ⟨i, hi, he⟩ := h; omega
      · refine ⟨by omega, ?_⟩
        rintro ((h | h) | h)
        · obtain ⟨i, hi, he⟩ := h; omega
        · obtain ⟨i, hi, he⟩ := h; omega
        · obtain ⟨i, hi, he⟩ := h; omega

/-! ## The surviving slots are `1` together with the primes -/

theorem survivors_eq {n : Nat} {A : Finset Nat} (hn : 1 ≤ n) (hH : Harmless A)
    (hcov : ∀ d, needed n d → strikeSet n d ⊆ A) :
    (candSet n ∪ ({2, 3, 5} ∩ range (n + 1))) \ A = insert 1 (Nat.primesBelow (n + 1)) := by
  have h1A : (1 : Nat) ∉ A := by
    intro h
    rcases hH 1 h with h0 | ⟨e, he2, hed, helt⟩
    · exact absurd h0 (by norm_num)
    · have : e ≤ 1 := Nat.le_of_dvd (by norm_num) hed
      omega
  ext j
  simp only [mem_sdiff, mem_union, mem_inter, mem_range, Finset.mem_insert,
    Nat.mem_primesBelow]
  constructor
  · rintro ⟨hjC, hjA⟩
    rcases hjC with hj | ⟨hjB, hjn⟩
    · have hjn : j ≤ n := (candSet_mem hj).1
      rcases survives hj hjA hH hcov with rfl | hp
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, hp⟩
    · have hpl : j = 2 ∨ j = 3 ∨ j = 5 := by simpa using hjB
      rcases hpl with rfl | rfl | rfl
      · exact Or.inr ⟨by omega, by decide⟩
      · exact Or.inr ⟨by omega, by decide⟩
      · exact Or.inr ⟨by omega, by decide⟩
  · rintro (rfl | ⟨hjlt, hp⟩)
    · exact ⟨Or.inl (candSet_one hn), h1A⟩
    · have hjn : j ≤ n := by omega
      have hjA : j ∉ A := prime_not_mem hp hH
      by_cases hjB : j ∈ ({2, 3, 5} : Finset Nat)
      · refine ⟨Or.inr ⟨?_, by omega⟩, hjA⟩
        simpa using hjB
      · have hj7 : 7 ≤ j := by
          rcases Nat.lt_or_ge j 7 with h | h
          · exfalso
            exact hjB (prime_small_aux j (by simpa using h) hp)
          · exact h
        have hp2 : j ≠ 2 := fun h => hjB (by rw [h]; norm_num)
        have hp3 : j ≠ 3 := fun h => hjB (by rw [h]; norm_num)
        have hp5 : j ≠ 5 := fun h => hjB (by rw [h]; norm_num)
        have hn2 : ¬ 2 ∣ j := fun hc => hp2 ((hp.dvd_iff_eq (by omega)).mp hc)
        have hn3 : ¬ 3 ∣ j := fun hc => hp3 ((hp.dvd_iff_eq (by omega)).mp hc)
        have hn5 : ¬ 5 ∣ j := fun hc => hp5 ((hp.dvd_iff_eq (by omega)).mp hc)
        exact ⟨Or.inl (candSet_of hjn hn2 hn3 hn5), hjA⟩

/-! ## The counting bound and the main theorem -/

theorem lt_mul_div_succ (n k : Nat) (hk : 0 < k) : n < k * (n / k + 1) := by
  have h1 : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  have h2 : n % k < k := Nat.mod_lt _ hk
  have h3 : k * (n / k + 1) = k * (n / k) + k := by ring
  omega

theorem pow16_bound (k : Nat) (hk : 1 ≤ k) : 65534 * k < 2 ^ (16 * k) - 1 := by
  have hsum := geom_mul (65536 : Nat) (by norm_num) k
  have hge : k ≤ ∑ i ∈ range k, 65536 ^ i := by
    have h1 : ∀ i ∈ range k, 1 ≤ (65536 : Nat) ^ i := fun i _ =>
      Nat.one_le_pow i 65536 (by norm_num)
    calc k = ∑ i ∈ range k, 1 := by simp
      _ ≤ ∑ i ∈ range k, 65536 ^ i := Finset.sum_le_sum h1
  have h2 : 2 ^ (16 * k) = 65536 ^ k := by
    rw [Nat.pow_mul]
  rw [h2]
  calc 65534 * k < 65535 * k := by omega
    _ ≤ 65535 * (∑ i ∈ range k, 65536 ^ i) := Nat.mul_le_mul_left _ hge
    _ = (∑ i ∈ range k, 65536 ^ i) * (65536 - 1) := by
        rw [show (65536 : Nat) - 1 = 65535 from rfl, Nat.mul_comm]
    _ = 65536 ^ k - 1 := hsum

theorem set_card_bound (n : Nat) {A : Finset Nat} (hA : A ⊆ range (n + 1)) :
    A.card < 2 ^ (16 * (n / 65534 + 1)) - 1 := by
  have hk : 1 ≤ n / 65534 + 1 := by omega
  have hcard : A.card ≤ n + 1 := by
    have := Finset.card_le_card hA
    simpa using this
  have hlt : n + 1 ≤ 65534 * (n / 65534 + 1) := by
    have h1 := Nat.div_mul_le_self n 65534
    have h2 : (n / 65534 + 1) * 65534 = n / 65534 * 65534 + 65534 := by ring
    have h3 : n = n / 65534 * 65534 + n % 65534 := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod n 65534).symm
    have h4 : n % 65534 < 65534 := Nat.mod_lt _ (by norm_num)
    omega
  have := pow16_bound (n / 65534 + 1) hk
  omega

theorem impl_correct (n : Nat) : impl n = primeCountSpec n := by
  set S : Nat := 16 * (n / 65534 + 1) with hSdef
  have hS : 0 < S := by omega
  have hS2 : 2 ≤ S := by omega
  obtain ⟨A, hA, hH, hcov⟩ := strikeAll_spec (n := n) (S := S) hS (n / 30 + 1) 0 ∅
    Harmless_empty (by
      intro d hd hb
      have h7 : periodStart 0 = 7 := rfl
      rw [h7] at hb
      exact absurd hd.1 (by omega))
  have hsubset : (candSet n ∪ ({2, 3, 5} ∩ range (n + 1))) \ A ⊆ range (n + 1) := by
    intro j hj
    rcases mem_sdiff.mp hj with ⟨hjc, -⟩
    rcases mem_union.mp hjc with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_inter.mp h).2
  have hcard : ((candSet n ∪ ({2, 3, 5} ∩ range (n + 1))) \ A).card < 2 ^ S - 1 :=
    set_card_bound n hsubset
  have hA' : strikeAll n S 0 (n / 30 + 1) 0 = blk S A := by
    simpa [blk_empty] using hA
  have hstrikes : Nat.lor 1 (strikeAll n S 0 (n / 30 + 1) 0) = blk S (insert 0 A) := by
    rw [hA']
    exact lor_one_blk hS A
  have hsurv : sdiff (cand n S) (Nat.lor 1 (strikeAll n S 0 (n / 30 + 1) 0))
      = blk S ((candSet n ∪ ({2, 3, 5} ∩ range (n + 1))) \ A) := by
    rw [cand_eq hS, hstrikes, blk_sdiff hS, Finset.union_assoc,
      zero_insert_sdiff (by simp [candSet])]
  have hkey : sdiff (cand n S) (Nat.lor 1 (strikeAll n S 0 (n / 30 + 1) 0)) % (Nat.shiftLeft 1 S - 1)
      = ((candSet n ∪ ({2, 3, 5} ∩ range (n + 1))) \ A).card := by
    rw [show Nat.shiftLeft 1 S - 1 = 2 ^ S - 1 from by rw [shiftLeft_one]]
    rw [hsurv]
    exact blk_mod hS2 _ hcard
  have hpi : (Nat.primesBelow (n + 1)).card = Nat.primeCounting n := by
    rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]
  show (sdiff (cand n S) (Nat.lor 1 (strikeAll n S 0 (n / 30 + 1) 0)) % (Nat.shiftLeft 1 S - 1)) - 1 = _
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have h0 : impl 0 = 0 := by decide
    have hpi0 : Nat.primeCounting 0 = 0 := by
      rw [Nat.primeCounting_eq_primeCounting'_succ, ← Nat.primesBelow_card_eq_primeCounting']
      decide
    have hS0 : S = 16 := by
      simp [hSdef]
    rw [hS0] at *
    exact h0.trans hpi0.symm
  · have hcov' : ∀ d, needed n d → strikeSet n d ⊆ A := by
      intro d hd
      apply hcov d hd
      have hd2 : d * d ≤ n := hd.2.2.2.2
      have hd7 : 7 ≤ d := hd.1
      have hdle : d ≤ n := by
        have hd1 : d ≤ d * d := by
          calc d = d * 1 := by rw [Nat.mul_one]
            _ ≤ d * d := Nat.mul_le_mul_left d (by omega)
        omega
      have h1 : n < 30 * (n / 30 + 1) := lt_mul_div_succ n 30 (by norm_num)
      omega
    have hsurvset := survivors_eq hn hH hcov'
    have h1P : (1 : Nat) ∉ Nat.primesBelow (n + 1) := by
      simp only [Nat.mem_primesBelow]
      exact fun h => Nat.not_prime_one h.2
    rw [hkey, hsurvset, Finset.card_insert_of_notMem h1P, hpi]
    exact Nat.add_sub_cancel _ 1

end Submission
