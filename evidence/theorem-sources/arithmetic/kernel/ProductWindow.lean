import Init

/-
Exact product-window accounting.  Dropping low input bits before multiplying
is valid only after accounting for their contribution to the high window.
This module proves identities; it makes no instruction-count claim.
-/
namespace R110Compression

theorem high_product_decomposition (x a base : Nat) (hb : 0 < base) :
    (x * a) / base = (x / base) * a + ((x % base) * a) / base := by
  have h : x * a = (x % base) * a + base * ((x / base) * a) := by
    calc
      x * a = (x % base + base * (x / base)) * a := by
        rw [Nat.mod_add_div]
      _ = (x % base) * a + base * ((x / base) * a) := by
        rw [Nat.add_mul, Nat.mul_assoc]
  rw [h, Nat.add_mul_div_left _ _ hb, Nat.add_comm]

theorem product_window_decomposition (x a base width : Nat) (hb : 0 < base) :
    ((x * a) / base) % width =
      ((x / base) * a + ((x % base) * a) / base) % width := by
  rw [high_product_decomposition x a base hb]

theorem drop_low_product_of_small (x a base : Nat) (hb : 0 < base)
    (hsmall : (x % base) * a < base) :
    (x * a) / base = (x / base) * a := by
  rw [high_product_decomposition x a base hb, Nat.div_eq_of_lt hsmall,
    Nat.add_zero]

theorem drop_low_product_window_of_zero_correction
    (x a base width : Nat) (hb : 0 < base)
    (hcarry : (((x % base) * a) / base) % width = 0) :
    ((x * a) / base) % width = ((x / base) * a) % width := by
  rw [product_window_decomposition x a base width hb, Nat.add_mod, hcarry]
  simp

-- This concrete counterexample is a check on the proposed rewrite, not an
-- implementation of a benchmark answer.
theorem dropping_low_product_is_unsound :
    (3 * 3 : Nat) / 4 ≠ (3 / 4) * 3 := by decide

end R110Compression

#print axioms R110Compression.high_product_decomposition
#print axioms R110Compression.product_window_decomposition
#print axioms R110Compression.drop_low_product_of_small
#print axioms R110Compression.drop_low_product_window_of_zero_correction
#print axioms R110Compression.dropping_low_product_is_unsound
