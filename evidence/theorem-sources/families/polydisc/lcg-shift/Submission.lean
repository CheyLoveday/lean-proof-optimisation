import Spec

/-! Replace power-of-two multiplication by the primitive left shift in the
coefficient bank only. The polynomial and discriminant algorithms are unchanged. -/

namespace Submission

def shiftedCoeffWord : Nat → Nat → Nat → Nat × Nat
  | 0, _, state => (0, state)
  | words + 1, shift, state =>
      let state' := lcgNext state
      let (tail, finalState) := shiftedCoeffWord words (shift + 64) state'
      (state' <<< shift + tail, finalState)

/-- The replacement is exactly the original bank's word assembly. -/
theorem shiftedCoeffWord_eq (words shift state : Nat) :
    shiftedCoeffWord words shift state = collectCoeffWord words shift state := by
  induction words generalizing shift state with
  | zero => rfl
  | succ words ih =>
    simp only [shiftedCoeffWord, collectCoeffWord, ih, Nat.shiftLeft_eq]


def shiftedCoefficients : Nat → Nat → Nat → Nat → List Int
  | 0, _, _, _ => []
  | count + 1, k, index, state =>
      let width := coefficientWidth k index
      let words := (width + 63) / 64
      let (word, state') := shiftedCoeffWord words 0 state
      centeredNonzeroCoeff width words word ::
        shiftedCoefficients count k (index + 1) state'

/-- The shifted representation generates the entire original coefficient list. -/
theorem shiftedCoefficients_eq (count k index state : Nat) :
    shiftedCoefficients count k index state = coefficientsFrom count k index state := by
  induction count generalizing index state with
  | zero => rfl
  | succ count ih =>
    simp only [shiftedCoefficients, coefficientsFrom, shiftedCoeffWord_eq, ih]

/-- Same polynomial input as `polyOf`, using only the primitive shift spelling. -/
def polyOfShift (n : Nat) : List Int :=
  let k := kbitsOf n
  1 :: shiftedCoefficients 24 k 1 (lcgSeed n)

theorem polyOfShift_eq (n : Nat) : polyOfShift n = polyOf n := by
  simp only [polyOfShift, polyOf, shiftedCoefficients_eq]

/-- Reuse the trusted PRS and Bareiss code with the identical coefficient bank. -/
def impl (n : Nat) : Int := discriminantFromPoly (polyOfShift n)

theorem impl_correct : ∀ n, impl n = discSpec n := by
  intro n
  simp only [impl, discSpec, polyOfShift_eq]

end Submission
