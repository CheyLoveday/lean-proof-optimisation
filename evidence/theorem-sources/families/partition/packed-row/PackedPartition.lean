import ReadableDP

namespace PackedPartition

/-- Keep the coefficients numbered zero through `width - 1`, least digit first. -/
def pack (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | width + 1, coefficients =>
      coefficients 0 + base * pack base width (fun i => coefficients (i + 1))

def digit (base word i : Nat) : Nat :=
  (word / base ^ i) % base

/-- Coefficients after multiplication by the monomial of degree `stride`. -/
def offset (stride : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if stride ≤ i then f (i - stride) else 0

def packedStep (base width stride word : Nat) : Nat :=
  (word + base ^ stride * word) % base ^ width

private theorem pack_congr (base width : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < width → f i = g i) : pack base width f = pack base width g := by
  induction width generalizing f g with
  | zero => rfl
  | succ width ih =>
      simp only [pack]
      rw [h 0 (by omega)]
      rw [ih _ _ (fun i hi => h (i + 1) (by omega))]

private theorem pack_zero (base width : Nat) : pack base width (fun _ => 0) = 0 := by
  induction width with
  | zero => rfl
  | succ width ih => simp [pack, ih]

private theorem pack_add (base width : Nat) (f g : Nat → Nat) :
    pack base width (fun i => f i + g i) = pack base width f + pack base width g := by
  induction width generalizing f g with
  | zero => rfl
  | succ width ih =>
      simp only [pack, ih, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

private theorem pack_split (base prefixWidth tailWidth : Nat) (f : Nat → Nat) :
    pack base (prefixWidth + tailWidth) f = pack base prefixWidth f +
      base ^ prefixWidth * pack base tailWidth (fun i => f (prefixWidth + i)) := by
  induction prefixWidth generalizing f with
  | zero => simp [pack]
  | succ width ih =>
      rw [Nat.succ_add]
      simp only [pack, ih, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc]
      have tailIndex : (fun i => f (width + i + 1)) = fun i => f (width.succ + i) := by
        funext i
        congr 1
        omega
      rw [tailIndex, Nat.add_assoc]

private theorem pack_lt (base width : Nat) (f : Nat → Nat)
    (hf : ∀ i, i < width → f i < base) : pack base width f < base ^ width := by
  induction width generalizing f with
  | zero => simp [pack]
  | succ width ih =>
      have head := hf 0 (by omega)
      have tail := ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
      have space := Nat.mul_le_mul_left base (Nat.succ_le_of_lt tail)
      rw [Nat.mul_succ] at space
      simp only [pack, Nat.pow_succ']
      omega

theorem digit_pack (base width : Nat) (f : Nat → Nat) (basePos : 0 < base)
    (hf : ∀ i, i < width → f i < base) (i : Nat) (hi : i < width) :
    digit base (pack base width f) i = f i := by
  induction width generalizing i f with
  | zero => omega
  | succ width ih =>
      have head := hf 0 (by omega)
      cases i with
      | zero =>
          simp only [digit, Nat.pow_zero, Nat.div_one, pack, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt head
      | succ i =>
          have strip :
              (f 0 + base * pack base width (fun j => f (j + 1))) / base =
                pack base width (fun j => f (j + 1)) := by
            rw [Nat.add_mul_div_left _ _ basePos, Nat.div_eq_of_lt head, Nat.zero_add]
          simp only [digit, Nat.pow_succ', ← Nat.div_div_eq_div_mul, pack, strip]
          exact ih (fun j => f (j + 1)) (fun j hj => hf (j + 1) (by omega)) i (by omega)

/-- A retained digit is the sum of the source digit and its shifted copy,
provided the sum is strictly below the radix at every retained index. -/
theorem packedStep_eq (base width stride : Nat) (f : Nat → Nat) (hs : stride ≤ width)
    (bound : ∀ i, i < width → f i + offset stride f i < base) :
    packedStep base width stride (pack base width f) =
      pack base width (fun i => f i + offset stride f i) := by
  let cut := width - stride
  have widthShift : width = stride + cut := by dsimp [cut]; omega
  have widthPrefix : width = cut + stride := by dsimp [cut]; omega
  have frontZero : pack base stride (offset stride f) = 0 := by
    rw [pack_congr base stride (offset stride f) (fun _ => 0)]
    · exact pack_zero base stride
    · intro i hi
      simp [offset, show ¬ stride ≤ i from by omega]
  have tail_eq : (fun i => offset stride f (stride + i)) = f := by
    funext i
    simp [offset, show stride ≤ stride + i from by omega]
  have shifted : pack base width (offset stride f) = base ^ stride * pack base cut f := by
    calc
      _ = pack base (stride + cut) (offset stride f) := congrArg (fun l => pack base l (offset stride f)) widthShift
      _ = _ := by rw [pack_split, frontZero, Nat.zero_add, tail_eq]
  have splitSource : pack base width f =
      pack base cut f + base ^ cut * pack base stride (fun i => f (cut + i)) := by
    calc
      _ = pack base (cut + stride) f := congrArg (fun l => pack base l f) widthPrefix
      _ = _ := pack_split base cut stride f
  have shiftSource : base ^ stride * pack base width f =
      pack base width (offset stride f) + base ^ width * pack base stride (fun i => f (cut + i)) := by
    calc
      _ = base ^ stride * pack base cut f +
          base ^ stride * (base ^ cut * pack base stride (fun i => f (cut + i))) := by
            rw [splitSource, Nat.mul_add]
      _ = _ := by rw [shifted, ← Nat.mul_assoc, ← Nat.pow_add, ← widthShift]
  unfold packedStep
  rw [shiftSource, ← Nat.add_assoc, Nat.add_mul_mod_self_left, ← pack_add]
  exact Nat.mod_eq_of_lt (pack_lt base width _ bound)

/-- Double the step size after folding one binary multiplicity factor.
A shift at or beyond the retained width leaves the entire word unchanged. -/
def factors (base width : Nat) : Nat → Nat → Nat → Nat
  | 0, _, word => word
  | fuel + 1, stride, word =>
      if stride < width then
        factors base width fuel (stride + stride) (packedStep base width stride word)
      else word

private theorem advance (width stride : Nat) (f q : Nat → Nat)
    (h : ∀ i, i < width → q i = f i + offset stride q i) :
    ∀ i, i < width → q i = (f i + offset stride f i) + offset (stride + stride) q i := by
  intro i hi
  by_cases within : stride ≤ i
  · have doubleOffset : offset stride q (i - stride) = offset (stride + stride) q i := by
      unfold offset
      by_cases twice : stride ≤ i - stride
      · rw [ite_eq_left twice, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right twice, ite_eq_right (by omega)]
    calc
      q i = f i + q (i - stride) := by simpa [offset, within] using h i hi
      _ = (f i + offset stride f i) + offset (stride + stride) q i := by
        rw [h (i - stride) (by omega), doubleOffset]
        simp [offset, within, Nat.add_assoc]
  · have beyond : ¬ stride + stride ≤ i := by omega
    simpa [offset, within, beyond] using h i hi

private theorem pack_done (base width stride : Nat) (f q : Nat → Nat)
    (hstop : width ≤ stride)
    (h : ∀ i, i < width → q i = f i + offset stride q i) :
    pack base width f = pack base width q := by
  apply pack_congr
  intro i hi
  simpa [offset, show ¬ stride ≤ i from by omega] using (h i hi).symm

private theorem factors_eq (base width : Nat) (q : Nat → Nat)
    (hq : ∀ i, i < width → q i < base) :
    ∀ (fuel stride : Nat) (f : Nat → Nat), 0 < stride → width ≤ stride + fuel →
      (∀ i, i < width → q i = f i + offset stride q i) →
      factors base width fuel stride (pack base width f) = pack base width q
  | 0, stride, f, _, hstop, h => by
      exact pack_done base width stride f q (by omega) h
  | fuel + 1, stride, f, positive, enough, h => by
      have stepped := advance width stride f q h
      by_cases active : stride < width
      · have bound : ∀ i, i < width → f i + offset stride f i < base := by
          intro i hi
          have eq := stepped i hi
          have lt := hq i hi
          omega
        rw [factors, ite_eq_left active, packedStep_eq base width stride f (by omega) bound]
        exact factors_eq base width q hq fuel (stride + stride)
          (fun i => f i + offset stride f i) (by omega) (by omega) stepped
      · rw [factors, ite_eq_right active]
        exact pack_done base width stride f q (by omega) h

/-- Apply one whole multiplicity row of the locked specification. -/
theorem packedCoin_eq (base width k : Nat)
    (bound : ∀ i, i < width → partAux (k + 1) i < base) :
    factors base width width (k + 1) (pack base width (partAux k)) =
      pack base width (partAux (k + 1)) := by
  apply factors_eq base width (partAux (k + 1)) bound
  · omega
  · omega
  · intro i _
    exact Submission.partAux_coin k i

private theorem sum_le_length_mul (count bound : Nat) (f : Nat → Nat)
    (h : ∀ i, i < count → f i ≤ bound) : Submission.S count f ≤ count * bound := by
  induction count generalizing f with
  | zero => simp [Submission.S]
  | succ count ih =>
      rw [Submission.S_succ, Nat.succ_mul]
      have tail := ih (fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega))
      rw [Nat.add_comm (count * bound) bound]
      exact Nat.add_le_add (h 0 (by omega)) tail

theorem partAux_bound (n : Nat) : ∀ k i : Nat, i ≤ n → partAux k i ≤ (n + 1) ^ k
  | 0, i, _ => by cases i <;> simp [partAux]
  | k + 1, i, hi => by
      rw [Submission.partAux_eq_S, Nat.pow_succ']
      have count : i / (k + 1) + 1 ≤ n + 1 := by
        have := Nat.div_le_self i (k + 1)
        omega
      calc
        _ ≤ (i / (k + 1) + 1) * ((n + 1) ^ k) :=
          sum_le_length_mul _ _ _ (fun j _ => partAux_bound n k _ (by omega))
        _ ≤ _ := Nat.mul_le_mul_right _ count

private theorem succ_le_pow (n : Nat) : n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ']
      omega

/-- A conservative power of two above every coefficient and every intermediate
shift-add sum through row `n` and column `n`. -/
def radix (n : Nat) : Nat := 2 ^ ((n + 1) * n + 1)

theorem partAux_lt_radix {n k i : Nat} (hk : k ≤ n) (hi : i ≤ n) :
    partAux k i < radix n := by
  calc
    _ ≤ (n + 1) ^ k := partAux_bound n k i hi
    _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hk
    _ ≤ (2 ^ (n + 1)) ^ n := Nat.pow_le_pow_left (succ_le_pow n) n
    _ < radix n := by
      unfold radix
      rw [← Nat.pow_mul, Nat.pow_succ']
      have h := Nat.two_pow_pos ((n + 1) * n)
      omega

def rows (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => factors (radix n) (n + 1) (n + 1) (k + 1) (rows n k)

theorem rows_eq (n : Nat) : ∀ k : Nat, k ≤ n →
    rows n k = pack (radix n) (n + 1) (partAux k)
  | 0, _ => by
      change 1 = 1 + radix n * pack (radix n) n (fun i => partAux 0 (i + 1))
      rw [pack_congr (radix n) n (fun i => partAux 0 (i + 1)) (fun _ => 0)]
      · simp [pack_zero]
      · intro i _
        rfl
  | k + 1, hk => by
      rw [rows, rows_eq n k (by omega)]
      exact packedCoin_eq (radix n) (n + 1) k (fun i hi => partAux_lt_radix hk (by omega))

def eval (n : Nat) : Nat :=
  digit (radix n) (rows n n) n

theorem eval_correct (n : Nat) : eval n = partitionSpec n := by
  unfold eval partitionSpec
  rw [rows_eq n n (Nat.le_refl _)]
  exact digit_pack (radix n) (n + 1) (partAux n)
    (Nat.two_pow_pos _) (fun i hi => partAux_lt_radix (Nat.le_refl _) (by omega)) n (by omega)

/-- The packed update loses the digit 2 if the radix is only 2. -/
theorem undersized_radix_carries : digit 2 (packedStep 2 2 1 3) 1 = 0 := rfl

theorem eval_zero : eval 0 = 1 := rfl

end PackedPartition
