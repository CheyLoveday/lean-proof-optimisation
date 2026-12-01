import R110CoupledCarryProbes
import Product

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace Q3

open R110CoupledCarryProbe
open FusedH3

def firstCoord (k : Nat) : Nat := 64 * (k % 256) + 61 * (k / 256)

def byteCoord (s : Nat) : Nat := 4096 * (s / 64) + 3 * (s % 64)

def secondCoord (k : Nat) : Nat := byteCoord (k % 256) + 3904 * (k / 256)

theorem firstCoord_injective {a b : Nat} (ha : a < 16384) (hb : b < 16384)
    (heq : firstCoord a = firstCoord b) : a = b := by
  have ha' := Nat.div_add_mod a 256
  have hb' := Nat.div_add_mod b 256
  have hmod := congrArg (fun n : Nat => n % 64) heq
  unfold firstCoord at heq hmod
  omega

theorem byteCoord_injective {a b : Nat} (ha : a < 256) (hb : b < 256)
    (heq : byteCoord a = byteCoord b) : a = b := by
  have ha' := Nat.div_add_mod a 64
  have hb' := Nat.div_add_mod b 64
  unfold byteCoord at heq
  omega

theorem secondCoord_injective {a b : Nat} (ha : a < 1024) (hb : b < 1024)
    (heq : secondCoord a = secondCoord b) : a = b := by
  have ha' := Nat.div_add_mod a 256
  have hb' := Nat.div_add_mod b 256
  have ha64 := Nat.div_add_mod (a % 256) 64
  have hb64 := Nat.div_add_mod (b % 256) 64
  have hmod := congrArg (fun n : Nat => n % 3) heq
  unfold secondCoord byteCoord at heq hmod
  omega

set_option maxHeartbeats 1000000 in
theorem a3_eq : a3 = sparseSum (fun j => 61 * j) (fun _ => 1) 64 := by decide

set_option maxHeartbeats 1000000 in
theorem m3_eq : m3 = sparseSum byteCoord (fun _ => 1) 256 := by decide

set_option maxHeartbeats 1000000 in
theorem c3_eq : c3 = sparseSum (fun j => 3904 * j) (fun _ => 1) 4 := by decide

set_option maxHeartbeats 1000000 in
theorem out3_eq : out3 = sparseSum (fun i => 3 * (i + 2)) (fun _ => 1) 254 := by decide

set_option maxHeartbeats 1000000 in
theorem rep3_eq : rep3 = sparseSum (fun i => 3 * i) (fun _ => 1) 256 := by decide

set_option maxHeartbeats 1000000 in
theorem plane3_eq : plane3 = sparseSum (fun i => 3 * i + 2) (fun _ => 1) 256 := by decide

theorem modulus3_eq : modulus3 = 2 ^ 768 - 1 := by decide

theorem mult3_eq : mult3 = 3 + 8 + 3 * 2 ^ 765 := by decide

theorem first_product_eq (f : Nat → Bool) :
    R110P256.iso f * a3 = sparseSum firstCoord (fun k => bitCoeff f (k % 256)) 16384 := by
  rw [iso_eq_sparseSum, Nat.mul_comm, a3_eq, sparseSum_bool_mul]
  apply sparseSum_congr <;> intro k hk
  · unfold firstCoord
    omega
  · rfl

theorem second_product_eq (f : Nat → Bool) :
    sparseSum byteCoord (bitCoeff f) 256 * c3 =
      sparseSum secondCoord (fun k => bitCoeff f (k % 256)) 1024 := by
  rw [Nat.mul_comm, c3_eq, sparseSum_bool_mul]
  apply sparseSum_congr <;> intro k hk
  · unfold secondCoord
    omega
  · rfl

end Q3
