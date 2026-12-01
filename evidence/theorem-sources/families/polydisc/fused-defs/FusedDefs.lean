import Spec

set_option maxRecDepth 4000000
set_option maxHeartbeats 0

namespace PolyFused

/-- Compute `trimLeading (cancelPseudoLeading lcG lcR dividend divisor)` in one pass. -/
def cancelPseudoLeadingTrim (lcG lcR : Int) : List Int → List Int → List Int
  | coefficient :: coefficients, divisor :: divisors =>
      let next := lcG * coefficient - lcR * divisor
      if next = 0 then cancelPseudoLeadingTrim lcG lcR coefficients divisors
      else next :: cancelPseudoLeading lcG lcR coefficients divisors
  | coefficient :: coefficients, [] =>
      let next := lcG * coefficient
      if next = 0 then cancelPseudoLeadingTrim lcG lcR coefficients []
      else next :: cancelPseudoLeading lcG lcR coefficients []
  | [], _ => []

@[simp] theorem cancelPseudoLeadingTrim_eq (lcG lcR : Int) (dividend divisor : List Int) :
    cancelPseudoLeadingTrim lcG lcR dividend divisor =
      trimLeading (cancelPseudoLeading lcG lcR dividend divisor) := by
  induction dividend generalizing divisor with
  | nil => cases divisor <;> rfl
  | cons coefficient coefficients ih =>
      cases divisor with
      | nil =>
          simp only [cancelPseudoLeadingTrim, cancelPseudoLeading]
          by_cases h : lcG * coefficient = 0
          · simp [h, trimLeading, ih]
          · simp [h, trimLeading]
      | cons divisor divisors =>
          simp only [cancelPseudoLeadingTrim, cancelPseudoLeading]
          by_cases h : lcG * coefficient - lcR * divisor = 0
          · simp [h, trimLeading, ih]
          · simp [h, trimLeading]

def pseudoRemainderGoTrimmed :
    Nat → Nat → List Int → List Int → Option (List Int)
  | 0, _, _, _ => none
  | fuel + 1, remaining, divisor, dividend =>
      let dividend := trimLeading dividend
      if dividend.length < divisor.length then
        some (scalePolynomial ((divisor.headD 0) ^ remaining) dividend)
      else
        match divisor, dividend with
        | lcG :: divisorTail, lcR :: dividendTail =>
            let next := cancelPseudoLeadingTrim lcG lcR dividendTail divisorTail
            pseudoRemainderGoTrimmed fuel (remaining - 1) divisor next
        | _, _ => none

@[simp] theorem pseudoRemainderGoTrimmed_eq (fuel remaining : Nat) (divisor dividend : List Int) :
    pseudoRemainderGoTrimmed fuel remaining divisor dividend =
      pseudoRemainderGo fuel remaining divisor dividend := by
  induction fuel generalizing remaining divisor dividend with
  | zero => rfl
  | succ fuel ih =>
      simp only [pseudoRemainderGoTrimmed, pseudoRemainderGo]
      split
      · rfl
      · split <;> simp_all

def pseudoRemainderTrimmed (dividend divisor : List Int) : Option (List Int) :=
  let dividend := trimLeading dividend
  let divisor := trimLeading divisor
  if divisor.isEmpty then none
  else if dividend.length < divisor.length then some dividend
  else
    pseudoRemainderGoTrimmed (dividend.length + 1)
      (dividend.length - divisor.length + 1) divisor dividend

@[simp] theorem pseudoRemainderTrimmed_eq (dividend divisor : List Int) :
    pseudoRemainderTrimmed dividend divisor = pseudoRemainder dividend divisor := by
  simp [pseudoRemainderTrimmed, pseudoRemainder]

def normalResultantGoTrimmed :
    Nat → Bool → List Int → List Int → Option Int
  | 0, _, _, _ => none
  | fuel + 1, initial, f, g =>
      match pseudoRemainderTrimmed f g with
      | none => none
      | some raw =>
          let divided :=
            if initial then some raw
            else exactDividePolynomial ((f.headD 0) ^ 2) raw
          match divided with
          | none => none
          | some coefficients =>
              match trimLeading coefficients with
              | [] => some 0
              | remainder =>
                  if remainder.length + 1 == g.length then
                    match remainder with
                    | [constant] => some constant
                    | _ => normalResultantGoTrimmed fuel false g remainder
                  else
                    none

@[simp] theorem normalResultantGoTrimmed_eq (fuel : Nat) (initial : Bool) (f g : List Int) :
    normalResultantGoTrimmed fuel initial f g = normalResultantGo fuel initial f g := by
  induction fuel generalizing initial f g with
  | zero => rfl
  | succ fuel ih =>
      simp only [normalResultantGoTrimmed, normalResultantGo,
        pseudoRemainderTrimmed_eq, ih]
      rfl

def normalResultantTrimmed (f g : List Int) : Option Int :=
  let f := trimLeading f
  let g := trimLeading g
  if f.length == g.length + 1 && !g.isEmpty then
    normalResultantGoTrimmed (g.length + 1) true f g
  else
    none

@[simp] theorem normalResultantTrimmed_eq (f g : List Int) :
    normalResultantTrimmed f g = normalResultant f g := by
  simp [normalResultantTrimmed, normalResultant]

example : cancelPseudoLeadingTrim 1 1 [1, 2] [1] = [2] := by rfl

#print axioms cancelPseudoLeadingTrim_eq
#print axioms pseudoRemainderGoTrimmed_eq
#print axioms pseudoRemainderTrimmed_eq
#print axioms normalResultantGoTrimmed_eq
#print axioms normalResultantTrimmed_eq

end PolyFused
