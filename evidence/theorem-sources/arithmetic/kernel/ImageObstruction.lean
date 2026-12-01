import Init

/-!
Finite Boolean foundations of the image-restricted affine-bit2 obstruction.

This is a research module, not a submission. It imports only Init. It proves
the scalar Rule 110 identities and finite image-window facts universally over
their Boolean inputs. No scalar-to-official-Spec adapter, generic arithmetic
fourth-difference theorem, or hardware instruction claim is asserted here.
-/

namespace ArithmeticCompression.ImageObstruction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def localRule (a b c : Bool) : Bool :=
  Bool.xor (b || c) (a && b && c)

def second (a b c d e : Bool) : Bool :=
  localRule (localRule a b c) (localRule b c d) (localRule c d e)

def secondFactored (a b c d e : Bool) : Bool :=
  Bool.xor
    (Bool.xor (Bool.xor c d) e)
    (Bool.xor (d && Bool.xor b e) (c && e && (d || (a && b))))

theorem second_factored (a b c d e : Bool) :
    second a b c d e = secondFactored a b c d e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

def image5 (a b c d e : Bool) : Prop :=
  ∃ p q r s t u v : Bool,
    localRule p q r = a ∧ localRule q r s = b ∧
    localRule r s t = c ∧ localRule s t u = d ∧ localRule t u v = e

/-- All five-bit words except 01010 have a seven-bit local predecessor. -/
theorem image5_iff_not_orphan (a b c d e : Bool) :
    image5 a b c d e ↔
      [a, b, c, d, e] ≠ [false, true, false, true, false] := by
  unfold image5
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    decide +kernel

/-- All four-bit output words occur; image restriction cannot delete a
three-bit Rule 110 input case. -/
theorem every_four_window (a b c d : Bool) :
    ∃ p q r s t u : Bool,
      localRule p q r = a ∧ localRule q r s = b ∧
      localRule r s t = c ∧ localRule s t u = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

def parity2 (g : Bool → Bool) : Bool := Bool.xor (g false) (g true)

def parity4 (g : Bool → Bool → Bool → Bool → Bool) : Bool :=
  parity2 fun a => parity2 fun b => parity2 fun c => parity2 fun d => g a b c d

theorem cube_abcd_e_one :
    parity4 (fun a b c d => second a b c d true) = true := by decide

theorem cube_bcde_a_one :
    parity4 (fun b c d e => second true b c d e) = true := by decide

theorem cube_acde_b_zero :
    parity4 (fun a c d e => second a false c d e) = false := by decide

theorem cube_abcd_in_image (a b c d : Bool) : image5 a b c d true := by
  rw [image5_iff_not_orphan]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem cube_bcde_in_image (b c d e : Bool) : image5 true b c d e := by
  rw [image5_iff_not_orphan]
  cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem cube_acde_in_image (a c d e : Bool) : image5 a false c d e := by
  rw [image5_iff_not_orphan]
  cases a <;> cases c <;> cases d <;> cases e <;> decide

/-- The three required quartic coefficient parities cannot factor as products
of five single coefficient parities. -/
theorem incompatible_quartics (a b c d e : Bool)
    (h1 : (a && b && c && d) = true)
    (h2 : (b && c && d && e) = true)
    (h3 : (a && c && d && e) = false) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp_all

/-- The precise factorized quartic signature needed by the arithmetic bridge.
The generic Nat affine-bit2 fourth-difference bridge is stated in the research
note and is not assumed as an axiom in this module. -/
def FourthParityLaw (g : Bool → Bool → Bool → Bool → Bool → Bool)
    (a b c d e : Bool) : Prop :=
  parity4 (fun u v w x => g u v w x true) = (a && b && c && d) ∧
  parity4 (fun v w x y => g true v w x y) = (b && c && d && e) ∧
  parity4 (fun u w x y => g u false w x y) = (a && c && d && e)

/-- Any Boolean circuit with factorized quartic signature fails somewhere on
the actual one-step image language. This is independent of arithmetic syntax. -/
theorem no_image_agreement_of_fourth_parity_law
    (g : Bool → Bool → Bool → Bool → Bool → Bool)
    (a b c d e : Bool) (hlaw : FourthParityLaw g a b c d e) :
    ¬ (∀ u v w x y, image5 u v w x y → g u v w x y = second u v w x y) := by
  intro h
  have heq1 : (fun u v w x => g u v w x true) =
      (fun u v w x => second u v w x true) := by
    funext u v w x
    exact h u v w x true (cube_abcd_in_image u v w x)
  have heq2 : (fun v w x y => g true v w x y) =
      (fun v w x y => second true v w x y) := by
    funext v w x y
    exact h true v w x y (cube_bcde_in_image v w x y)
  have heq3 : (fun u w x y => g u false w x y) =
      (fun u w x y => second u false w x y) := by
    funext u w x y
    exact h u false w x y (cube_acde_in_image u w x y)
  have h1 : (a && b && c && d) = true := by
    rw [← hlaw.1, heq1]
    exact cube_abcd_e_one
  have h2 : (b && c && d && e) = true := by
    rw [← hlaw.2.1, heq2]
    exact cube_bcde_a_one
  have h3 : (a && c && d && e) = false := by
    rw [← hlaw.2.2, heq3]
    exact cube_acde_b_zero
  exact incompatible_quartics a b c d e h1 h2 h3

/-- Computing the output from a valid spatial-difference pair is exact.
The next spatial difference is a separate obligation. -/
theorem output_from_spatial_difference (a b c : Bool) :
    localRule a b c =
      (Bool.xor b c || (b && Bool.xor a b)) := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms ArithmeticCompression.ImageObstruction.second_factored
#print axioms ArithmeticCompression.ImageObstruction.image5_iff_not_orphan
#print axioms ArithmeticCompression.ImageObstruction.every_four_window
#print axioms ArithmeticCompression.ImageObstruction.cube_abcd_e_one
#print axioms ArithmeticCompression.ImageObstruction.cube_bcde_a_one
#print axioms ArithmeticCompression.ImageObstruction.cube_acde_b_zero
#print axioms ArithmeticCompression.ImageObstruction.cube_abcd_in_image
#print axioms ArithmeticCompression.ImageObstruction.cube_bcde_in_image
#print axioms ArithmeticCompression.ImageObstruction.cube_acde_in_image
#print axioms ArithmeticCompression.ImageObstruction.incompatible_quartics
#print axioms ArithmeticCompression.ImageObstruction.no_image_agreement_of_fourth_parity_law
#print axioms ArithmeticCompression.ImageObstruction.output_from_spatial_difference

end ArithmeticCompression.ImageObstruction
