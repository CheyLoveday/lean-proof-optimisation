import Q3RegularFold

namespace Q3Carry

open DeepReviewLocal
open FusedH3
open Q3Decoder

/-- The base-eight weighted value of a finite digit sequence. -/
def weightedSum (coeff : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => weightedSum coeff k + coeff k * 8 ^ k

/-- Low digits accumulated under ordinary base-eight addition and the carry
above them. The terminal carry is deliberately not identified with the input. -/
def carryPrefix (coeff : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let previous := carryPrefix coeff k
    let total := coeff k + 1 + previous.2
    (previous.1 + (total % 8) * 8 ^ k, total / 8)

/-- The natural (not assumed cyclic) carry before digit `k`. -/
def carryAt (coeff : Nat → Nat) (k : Nat) : Nat := (carryPrefix coeff k).2

/-- The residue at one base-eight position. -/
def carryDigit (coeff : Nat → Nat) (k : Nat) : Nat :=
  (coeff k + 1 + carryAt coeff k) % 8

@[simp] theorem carryPrefix_zero_fst (coeff : Nat → Nat) :
    (carryPrefix coeff 0).1 = 0 := rfl

@[simp] theorem carryPrefix_zero_snd (coeff : Nat → Nat) :
    (carryPrefix coeff 0).2 = 0 := rfl

@[simp] theorem carryPrefix_succ_fst (coeff : Nat → Nat) (k : Nat) :
    (carryPrefix coeff (k + 1)).1 = (carryPrefix coeff k).1 + carryDigit coeff k * 8 ^ k := rfl

@[simp] theorem carryPrefix_succ_snd (coeff : Nat → Nat) (k : Nat) :
    (carryPrefix coeff (k + 1)).2 = (coeff k + 1 + carryAt coeff k) / 8 := rfl

/-- A single base-eight place transports the old carry and adds its coefficient.
The arithmetic holds without any Boolean or terminal-carry assumption. -/
theorem carry_component (a c p : Nat) :
    (a + 1 + c) % 8 * p + (a + 1 + c) / 8 * (p * 8) = c * p + (a + 1) * p := by
  calc
    (a + 1 + c) % 8 * p + (a + 1 + c) / 8 * (p * 8) =
        (a + 1 + c) % 8 * p + 8 * ((a + 1 + c) / 8) * p := by
      congr 1
      rw [← Nat.mul_assoc ((a + 1 + c) / 8) p 8,
        Nat.mul_comm ((a + 1 + c) / 8 * p) 8,
        Nat.mul_assoc 8 ((a + 1 + c) / 8) p]
    _ = ((a + 1 + c) % 8 + 8 * ((a + 1 + c) / 8)) * p := by rw [Nat.add_mul]
    _ = (8 * ((a + 1 + c) / 8) + (a + 1 + c) % 8) * p := by
      rw [Nat.add_comm ((a + 1 + c) % 8)]
    _ = (a + 1 + c) * p := by rw [Nat.div_add_mod (a + 1 + c) 8]
    _ = c * p + (a + 1) * p := by rw [Nat.add_mul]; omega

/-- The actual integer prefix invariant; no terminal-carry equation is needed. -/
theorem carry_telescope (coeff : Nat → Nat) (k : Nat) :
    (carryPrefix coeff k).1 + carryAt coeff k * 8 ^ k =
      weightedSum (fun i => coeff i + 1) k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [weightedSum, carryPrefix_succ_fst,
      show carryAt coeff (i + 1) = (coeff i + 1 + carryAt coeff i) / 8 from
        carryPrefix_succ_snd coeff i,
      Nat.pow_succ, show carryDigit coeff i = (coeff i + 1 + carryAt coeff i) % 8 from rfl,
      Nat.add_assoc (carryPrefix coeff i).1
        ((coeff i + 1 + carryAt coeff i) % 8 * 8 ^ i)
        ((coeff i + 1 + carryAt coeff i) / 8 * (8 ^ i * 8)),
      carry_component (coeff i) (carryAt coeff i) (8 ^ i),
      ← Nat.add_assoc (carryPrefix coeff i).1 (carryAt coeff i * 8 ^ i)
        ((coeff i + 1) * 8 ^ i),
      ih]

/-- The accumulated low digits cannot cause a carry into the next octet. -/
theorem carryPrefix_lt (coeff : Nat → Nat) (k : Nat) :
    (carryPrefix coeff k).1 < 8 ^ k := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [carryPrefix_succ_fst]
    have hmod : carryDigit coeff i < 8 := by
      exact Nat.mod_lt _ (by decide)
    have hmul : carryDigit coeff i * 8 ^ i ≤ 7 * 8 ^ i :=
      Nat.mul_le_mul_right (8 ^ i) (by omega)
    have hnext : 8 ^ (i + 1) = 8 ^ i * 8 := Nat.pow_succ 8 i
    omega

/-- Extract the intended residue from the actual packed prefix. -/
theorem carry_div_digit (coeff : Nat → Nat) (k : Nat) :
    (carryPrefix coeff (k + 1)).1 / 8 ^ k % 8 = carryDigit coeff k := by
  have hprevious := carryPrefix_lt coeff k
  have hdiv : (carryPrefix coeff (k + 1)).1 / 8 ^ k = carryDigit coeff k := by
    rw [carryPrefix_succ_fst, Nat.mul_comm (carryDigit coeff k) (8 ^ k),
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hprevious, Nat.zero_add]
  rw [hdiv]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- Modulo eight leaves the third binary digit intact. -/
theorem octet_mod_bit2 (x : Nat) : (x % 8).testBit 2 = x.testBit 2 := by
  rw [show (8 : Nat) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow]
  simp

/-- Extract bit two of one base-eight digit from the actual packed prefix. -/
theorem carry_prefix_bit2 (coeff : Nat → Nat) (k : Nat) :
    (carryPrefix coeff (k + 1)).1.testBit (3 * k + 2) =
      (carryDigit coeff k).testBit 2 := by
  have hprevious := carryPrefix_lt coeff k
  have hpow : (2 : Nat) ^ (3 * k) = 8 ^ k := by rw [Nat.pow_mul]
  have hprevious' : (carryPrefix coeff k).1 < 2 ^ (3 * k) := by rw [hpow]; exact hprevious
  calc
    (carryPrefix coeff (k + 1)).1.testBit (3 * k + 2) =
        (8 ^ k * carryDigit coeff k + (carryPrefix coeff k).1).testBit (3 * k + 2) := by
      rw [carryPrefix_succ_fst]
      ac_rfl
    _ = (carryDigit coeff k).testBit 2 := by
      rw [← hpow, Nat.testBit_two_pow_mul_add _ hprevious']
      simp only [if_neg (show ¬3 * k + 2 < 3 * k by omega),
        show 3 * k + 2 - 3 * k = 2 by omega]

/-- One natural carry bit has the same natural value as its Boolean encoding. -/
theorem bit_of_nat_carry (x : Nat) (hx : x ≤ 1) : bit (decide (x = 1)) = x := by
  have h : x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl <;> decide

/-- The three-neighbour coefficient before adding the uniform repetition. -/
def localCoeff (l c r : Bool) : Nat := bit l + 3 * bit c + 3 * bit r

theorem local_coefficient_plus_one (l c r : Bool) : localCoeff l c r + 1 = localSum l c r := by
  cases l <;> cases c <;> cases r <;> decide

/-- The local division by eight is exactly the Boolean outgoing carry. -/
theorem local_outgoing (l c r : Bool) (x : Nat) (hx : x ≤ 1) :
    (localSum l c r + x) / 8 = bit (outgoing l c r (decide (x = 1))) := by
  have h : x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl <;>
    cases l <;> cases c <;> cases r <;> decide

/-- For adjacent shared triples, the guard propagates for the whole finite chain.
The conclusion does not assert anything about a terminal-to-initial carry cycle. -/
theorem carry_bool_guard (l c r : Nat → Bool)
    (hleft : ∀ i, l (i + 1) = c i) (hright : ∀ i, c (i + 1) = r i)
    (coeff : Nat → Nat)
    (hcoeff : ∀ i, coeff i = localCoeff (l i) (c i) (r i)) (k : Nat) :
    carryAt coeff k ≤ 1 ∧
      (carryAt coeff k = 1 → l k = true ∧ c k = true) := by
  induction k with
  | zero => simp [carryAt, carryPrefix]
  | succ i ih =>
    have hin : IncomingAdmissible (l i) (c i) (r i) (decide (carryAt coeff i = 1)) := by
      intro he
      have hi : carryAt coeff i = 1 := by simpa using he
      exact ih.2 hi
    have hcarry : carryAt coeff (i + 1) = bit (l i && c i && r i) := by
      calc
        carryAt coeff (i + 1) = (localSum (l i) (c i) (r i) + carryAt coeff i) / 8 := by
          change (coeff i + 1 + carryAt coeff i) / 8 =
            (localSum (l i) (c i) (r i) + carryAt coeff i) / 8
          rw [hcoeff i, local_coefficient_plus_one]
        _ = bit (outgoing (l i) (c i) (r i) (decide (carryAt coeff i = 1))) :=
          local_outgoing (l i) (c i) (r i) (carryAt coeff i) ih.1
        _ = bit (l i && c i && r i) := by
          rw [outgoing_eq_and (l i) (c i) (r i) _ hin]
    constructor
    · rw [hcarry]
      cases b : (l i && c i && r i) <;> simp [bit]
    · rw [hleft, hright]
      intro hout
      rw [hcarry] at hout
      cases hb : (l i && c i && r i) with
      | false => simp [bit, hb] at hout
      | true =>
        have hbc : (l i = true ∧ c i = true) ∧ r i = true := by simpa using hb
        exact ⟨hbc.1.2, hbc.2⟩

/-- Under the propagated guard, each actual residue has the Rule 110 bit. -/
theorem guarded_rule_bit (l c r : Nat → Bool)
    (hleft : ∀ i, l (i + 1) = c i) (hright : ∀ i, c (i + 1) = r i)
    (coeff : Nat → Nat)
    (hcoeff : ∀ i, coeff i = localCoeff (l i) (c i) (r i)) (k : Nat) :
    (carryPrefix coeff (k + 1)).1.testBit (3 * k + 2) = rule110 (l k) (c k) (r k) := by
  have hg := carry_bool_guard l c r hleft hright coeff hcoeff k
  have hnat : bit (decide (carryAt coeff k = 1)) = carryAt coeff k :=
    bit_of_nat_carry (carryAt coeff k) hg.1
  have hsum : coeff k + 1 + carryAt coeff k =
      localSum (l k) (c k) (r k) + bit (decide (carryAt coeff k = 1)) := by
    rw [hcoeff k, hnat, local_coefficient_plus_one]
  have hdigit : carryDigit coeff k =
      (localSum (l k) (c k) (r k) + bit (decide (carryAt coeff k = 1))) % 8 := by
    exact congrArg (fun z : Nat => z % 8) hsum
  rw [carry_prefix_bit2, hdigit, octet_mod_bit2]
  apply bit2_stable_under_admissible_carry
  intro he
  have hk : carryAt coeff k = 1 := by simpa using he
  exact hg.2 hk

/-- The three cyclic neighbour terms at one position, without the +1 repetition. -/
def cyclicCoeff (N : Nat) (row : Nat → Bool) (i : Nat) : Nat :=
  localCoeff (row ((i + N - 1) % N)) (row (i % N)) (row ((i + 1) % N))

/-- A positive cyclic index propagates the left adjacency identity. -/
theorem cyclic_left (N : Nat) (row : Nat → Bool) (hn : 0 < N) (i : Nat) :
    row ((i + 1 + N - 1) % N) = row (i % N) := by
  have hi : i + 1 + N - 1 = i + N := by omega
  rw [hi, Nat.add_mod_right]

/-- Prefix arithmetic specialized to the actual cyclic coefficient convention. -/
theorem cyclic_carry_rule_bit (N : Nat) (row : Nat → Bool) (hn : 0 < N) (k : Nat) :
    (carryPrefix (cyclicCoeff N row) (k + 1)).1.testBit (3 * k + 2) =
      rule110 (row ((k + N - 1) % N)) (row (k % N)) (row ((k + 1) % N)) := by
  apply guarded_rule_bit
    (fun i => row ((i + N - 1) % N))
    (fun i => row (i % N))
    (fun i => row ((i + 1) % N))
    (fun i => cyclic_left N row hn i)
    (fun _ => rfl)
    (cyclicCoeff N row)
    (fun _ => rfl)

theorem localCoeff_le_seven (l c r : Bool) : localCoeff l c r ≤ 7 := by
  cases l <;> cases c <;> cases r <;> decide

/-- The weighted cyclic coefficients use only the digits zero through seven. -/
theorem cyclicCoeff_le_seven (N : Nat) (row : Nat → Bool) (i : Nat) :
    cyclicCoeff N row i ≤ 7 := by
  exact localCoeff_le_seven _ _ _

/-- A bounded base-eight digit sequence stays below the next power. -/
theorem weightedSum_lt_pow (coeff : Nat → Nat) (hbound : ∀ i, coeff i ≤ 7) (k : Nat) :
    weightedSum coeff k < 8 ^ k := by
  induction k with
  | zero => simp [weightedSum]
  | succ i ih =>
    rw [weightedSum]
    have hmul : coeff i * 8 ^ i ≤ 7 * 8 ^ i := Nat.mul_le_mul_right _ (hbound i)
    have hnext : 8 ^ (i + 1) = 8 ^ i * 8 := Nat.pow_succ 8 i
    omega

/-- Positive missing base-eight mass from one coefficient creates a positive sum. -/
theorem weightedSum_pos (coeff : Nat → Nat) (k i : Nat) (hi : i < k)
    (hpos : 0 < coeff i) : 0 < weightedSum coeff k := by
  induction k with
  | zero => omega
  | succ j ih =>
    rw [weightedSum]
    by_cases hij : i = j
    · subst i
      have hp : 0 < coeff j * 8 ^ j := Nat.mul_pos hpos (Nat.pow_pos (by decide))
      omega
    · have hp := ih (by omega)
      omega

/-- The digit complements account exactly for all missing mass. -/
theorem weightedSum_complement (coeff : Nat → Nat) (hbound : ∀ i, coeff i ≤ 7) (k : Nat) :
    weightedSum coeff k + weightedSum (fun i => 7 - coeff i) k = 8 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [weightedSum, weightedSum]
    have hs : coeff i + (7 - coeff i) = 7 := by have := hbound i; omega
    have hp : 0 < 8 ^ i := Nat.pow_pos (by decide)
    calc
      (weightedSum coeff i + coeff i * 8 ^ i) +
          (weightedSum (fun j => 7 - coeff j) i + (7 - coeff i) * 8 ^ i) =
        weightedSum coeff i + weightedSum (fun j => 7 - coeff j) i +
          coeff i * 8 ^ i + (7 - coeff i) * 8 ^ i := by omega
      _ = weightedSum coeff i + weightedSum (fun j => 7 - coeff j) i +
          (coeff i * 8 ^ i + (7 - coeff i) * 8 ^ i) := by
            rw [Nat.add_assoc (weightedSum coeff i + weightedSum (fun j => 7 - coeff j) i)
              (coeff i * 8 ^ i) ((7 - coeff i) * 8 ^ i)]
      _ = weightedSum coeff i + weightedSum (fun j => 7 - coeff j) i +
          (coeff i + (7 - coeff i)) * 8 ^ i := by
            rw [Nat.add_mul (coeff i) (7 - coeff i) (8 ^ i)]
      _ = (8 ^ i - 1) + 7 * 8 ^ i := by rw [ih, hs]
      _ = 8 ^ i * 8 - 1 := by omega

/-- The all-seven word is the modulus endpoint. -/
theorem weightedSum_seven (k : Nat) : weightedSum (fun _ => 7) k = 8 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [weightedSum, ih]
    have hp : 0 < 8 ^ i := Nat.pow_pos (by decide)
    omega

/-- A zero centre has coefficient at most four, not the all-one coefficient seven. -/
theorem localCoeff_centre_false (l r : Bool) : localCoeff l false r ≤ 4 := by
  cases l <;> cases r <;> decide

/-- Canonical non-all-one coefficient mass, expressed by a concrete zero cell. -/
theorem cyclic_weighted_lt_modulus (N : Nat) (row : Nat → Bool) (_hn : 0 < N)
    (hzero : ∃ i, i < N ∧ row i = false) :
    weightedSum (cyclicCoeff N row) N < 8 ^ N - 1 := by
  rcases hzero with ⟨k, hk, hz⟩
  have hc : cyclicCoeff N row k ≤ 4 := by
    simp only [cyclicCoeff, Nat.mod_eq_of_lt hk, hz]
    exact localCoeff_centre_false _ _
  have hm := weightedSum_complement (cyclicCoeff N row) (cyclicCoeff_le_seven N row) N
  have hp : 0 < weightedSum (fun i => 7 - cyclicCoeff N row i) N :=
    weightedSum_pos (fun i => 7 - cyclicCoeff N row i) N k hk (by omega)
  omega

/-- The all-one coefficient word is the exact all-one endpoint. -/
theorem cyclic_weighted_all_one (N : Nat) (row : Nat → Bool) (hrow : ∀ i, row i = true) :
    weightedSum (cyclicCoeff N row) N = 8 ^ N - 1 := by
  have hc : cyclicCoeff N row = fun _ => 7 := by
    funext i
    simp [cyclicCoeff, localCoeff, bit, hrow]
  rw [hc, weightedSum_seven]

#print axioms weightedSum_lt_pow
#print axioms weightedSum_complement
#print axioms cyclic_weighted_lt_modulus
#print axioms cyclic_weighted_all_one

#print axioms guarded_rule_bit
#print axioms cyclic_carry_rule_bit
#print axioms cyclicCoeff_le_seven

#print axioms local_outgoing
#print axioms carry_bool_guard

#print axioms carry_telescope
#print axioms carryPrefix_lt
#print axioms carry_div_digit
#print axioms carry_prefix_bit2

end Q3Carry
