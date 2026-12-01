import Spec
import DisplacementPeriod

/-! The locked cyclic list update, represented by periodic integer rows. -/

namespace Workbench.Rule110AllWidths

open Workbench.ReturnTime

abbrev Row := Int → Bool

def update (x : Row) : Row :=
  fun i => rule110 (x (i - 1)) (x i) (x (i + 1))

def shift (s : Int) (x : Row) : Row := fun i => x (i - s)

def Periodic (N : Int) (x : Row) : Prop :=
  ∀ i j : Int, i % N = j % N → x i = x j

theorem update_shift (s : Int) (x : Row) : update (shift s x) = shift s (update x) := by
  funext i
  simp only [update, shift]
  rw [show i - 1 - s = i - s - 1 by omega, show i + 1 - s = i - s + 1 by omega]

theorem shift_iterate (q : Nat) (s : Int) (x : Row) :
    iterate (shift s) q x = shift (s * (q : Int)) x := by
  induction q with
  | zero =>
    funext i
    simp [iterate, shift]
  | succ q ih =>
    funext i
    rw [show iterate (shift s) (q + 1) x = shift s (iterate (shift s) q x) by rfl, ih]
    simp only [shift, Int.natCast_succ, Int.mul_add, Int.mul_one]
    rw [show i - s - s * (q : Int) = i - (s * (q : Int) + s) by omega]

theorem update_periodic {N : Int} {x : Row} (hx : Periodic N x) :
    Periodic N (update x) := by
  intro i j hij
  simp only [update]
  rw [hx (i - 1) (j - 1) (by rw [Int.sub_emod i, Int.sub_emod j, hij]),
      hx i j hij,
      hx (i + 1) (j + 1) (by rw [Int.add_emod i, Int.add_emod j, hij])]

theorem orbit_periodic {N : Int} {x : Row} (hx : Periodic N x) (t : Nat) :
    Periodic N (iterate update t x) := by
  induction t with
  | zero => exact hx
  | succ t ih => exact update_periodic ih

def read (n : Nat) (x : Row) : List Bool := List.ofFn fun i : Fin n => x i.val

@[simp] theorem read_length (n : Nat) (x : Row) : (read n x).length = n :=
  List.length_ofFn

private theorem read_getD {n i : Nat} (x : Row) (hi : i < n) :
    (read n x).getD i false = x i := by
  rw [List.getD_eq_getElem?_getD]
  simp [read, hi]

private theorem left_residue {n i : Nat} (hn : 0 < n) :
    (((i + n - 1) % n : Nat) : Int) = ((i : Int) - 1) % (n : Int) := by
  rw [← Int.ofNat_mod_ofNat, Int.ofNat_sub (by omega : 1 ≤ i + n)]
  change ((↑i + ↑n - 1 : Int) % ↑n) = _
  rw [show (↑i + ↑n - 1 : Int) = (i : Int) - 1 + n by omega, Int.add_emod_right]

/-- The same left, centre and right cells are read by the locked list update. -/
theorem stepRow_read {n : Nat} (hn : 0 < n) {x : Row} (hx : Periodic (n : Int) x) :
    stepRow (read n x) = read n (update x) := by
  apply List.ext_getElem (by simp [stepRow])
  intro i hi _
  simp only [stepRow, List.getElem_map, List.getElem_range, read, List.length_ofFn, List.getElem_ofFn]
  change rule110 ((read n x).getD ((i + n - 1) % n) false)
      ((read n x).getD i false) ((read n x).getD ((i + 1) % n) false) = update x i
  have hi' : i < n := by simpa [stepRow] using hi
  rw [read_getD x (Nat.mod_lt _ hn), read_getD x hi', read_getD x (Nat.mod_lt _ hn)]
  simp only [update]
  have left : x (((i + n - 1) % n : Nat) : Int) = x ((i : Int) - 1) :=
    hx _ _ (by rw [left_residue hn, Int.emod_emod])
  have right : x (((i + 1) % n : Nat) : Int) = x ((i : Int) + 1) :=
    hx _ _ (by rw [← Int.ofNat_mod_ofNat, Int.emod_emod]; rfl)
  rw [left, right]

theorem read_injective {n : Nat} (hn : 0 < n) {x y : Row}
    (hx : Periodic (n : Int) x) (hy : Periodic (n : Int) y)
    (h : read n x = read n y) : x = y := by
  funext j
  let k := j % (n : Int)
  have hk0 : 0 ≤ k := Int.emod_nonneg _ (by omega)
  have hk : k.toNat < n := (Int.toNat_lt hk0).mpr (Int.emod_lt_of_pos _ (by omega))
  have hcongr : j % (n : Int) = ((k.toNat : Nat) : Int) % (n : Int) := by
    rw [Int.toNat_of_nonneg hk0]
    exact (Int.emod_emod _ _).symm
  rw [hx _ k.toNat hcongr, hy _ k.toNat hcongr, ← read_getD x hk, ← read_getD y hk, h]

theorem iterate_stepRow_read {n : Nat} (hn : 0 < n) {x : Row}
    (hx : Periodic (n : Int) x) (t : Nat) :
    iterate stepRow t (read n x) = read n (iterate update t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change stepRow (iterate stepRow t (read n x)) = read n (update (iterate update t x))
    rw [ih, stepRow_read hn (orbit_periodic hx t)]

end Workbench.Rule110AllWidths
