import Init.Data.Nat.Bitwise.Lemmas

/-
Exact projection arithmetic for the Rule 110 q3 initializer handoff.
These theorems quantify over arbitrary natural numbers. They do not assume
a source-grid invariant or discard a multiplication remainder. No concrete
Rule 110 runtime is imported, and this file is not a submission candidate.
-/

namespace R110Compression.Projection

/-- Pull a mask through a right shift, retaining its exact original positions. -/
theorem masked_shift_pullback (x mask shift : Nat) :
    (((x >>> shift) &&& mask) <<< shift) = x &&& (mask <<< shift) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : shift ≤ i
  · simp [h, Nat.add_sub_of_le h]
  · simp [h]

/-- A common binary scale can be kept across an arbitrary multiplication. -/
theorem shiftLeft_mul (x factor shift : Nat) :
    (x <<< shift) * factor = (x * factor) <<< shift := by
  simp only [Nat.shiftLeft_eq]
  ac_rfl

/-- Remove an intermediate right shift by moving its mask and final shift.
This is exact because the hoisted mask supplies the full common scale. -/
theorem masked_mul_shift_fusion (x mask factor shift finalShift : Nat) :
    ((((x >>> shift) &&& mask) * factor) >>> finalShift) =
      (((x &&& (mask <<< shift)) * factor) >>> (shift + finalShift)) := by
  rw [← masked_shift_pullback x mask shift]
  rw [shiftLeft_mul, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

/-- Retain a phase in the observed result by lowering the final right shift. -/
theorem masked_output_phase (x mask finalShift phase : Nat) :
    (((x >>> (finalShift + phase)) &&& mask) <<< phase) =
      (x >>> finalShift) &&& (mask <<< phase) := by
  rw [Nat.shiftRight_add]
  exact masked_shift_pullback (x >>> finalShift) mask phase

/-- The phase shift also transports fixed output bits, via exact OR distribution. -/
theorem masked_output_override_phase (x mask override finalShift phase : Nat) :
    ((((x >>> (finalShift + phase)) &&& mask) ||| override) <<< phase) =
      ((x >>> finalShift) &&& (mask <<< phase)) ||| (override <<< phase) := by
  rw [Nat.shiftLeft_or_distrib, masked_output_phase]

/-- Abstract form of q3's post-mixer two-product projection.
The first multiplication has already been included in `x`. -/
def project (x mask factor outputMask override shift finalShift : Nat) : Nat :=
  (((((x >>> shift) &&& mask) * factor) >>> finalShift) &&& outputMask) ||| override

/-- Same projection with the first right shift absorbed into the mask. -/
def projectHoisted (x mask factor outputMask override shift finalShift : Nat) : Nat :=
  ((((x &&& (mask <<< shift)) * factor) >>> (shift + finalShift)) &&& outputMask) |||
    override

theorem projectHoisted_eq_project
    (x mask factor outputMask override shift finalShift : Nat) :
    projectHoisted x mask factor outputMask override shift finalShift =
      project x mask factor outputMask override shift finalShift := by
  unfold projectHoisted project
  rw [← masked_mul_shift_fusion]

/-- Moving the output mask and forced bits transports the whole projection.
For q3 high phase use `phase=2`, `finalShift=11710`, and `shift=3874`. -/
theorem project_phase
    (x mask factor outputMask override shift finalShift phase : Nat) :
    project x mask factor (outputMask <<< phase) (override <<< phase)
        shift finalShift =
      (project x mask factor outputMask override shift (finalShift + phase)) <<< phase := by
  unfold project
  exact (masked_output_override_phase
    (((x >>> shift) &&& mask) * factor) outputMask override finalShift phase).symm

/-- Hoisting and output-phase retention compose without additional assumptions. -/
theorem projectHoisted_phase
    (x mask factor outputMask override shift finalShift phase : Nat) :
    projectHoisted x mask factor (outputMask <<< phase) (override <<< phase)
        shift finalShift =
      (project x mask factor outputMask override shift (finalShift + phase)) <<< phase := by
  rw [projectHoisted_eq_project, project_phase]

/-- The exact shift/override parameters of `initHigh`, with arbitrary operands.
Identifying the concrete masks remains a separate literal equality. -/
theorem q3_high_projection (x mask factor outputMask : Nat) :
    project x mask factor (outputMask <<< 2) 4 3874 11710 =
      4 * project x mask factor outputMask 1 3874 11712 := by
  calc
    project x mask factor (outputMask <<< 2) 4 3874 11710 =
        (project x mask factor outputMask 1 3874 11712) <<< 2 :=
      project_phase x mask factor outputMask 1 3874 11710 2
    _ = 4 * project x mask factor outputMask 1 3874 11712 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.mul_comm _ 4

/-- The hoisted high initializer has the same exact factor-four relation. -/
theorem q3_high_hoisted_projection (x mask factor outputMask : Nat) :
    projectHoisted x mask factor (outputMask <<< 2) 4 3874 11710 =
      4 * project x mask factor outputMask 1 3874 11712 := by
  rw [projectHoisted_eq_project, q3_high_projection]

end R110Compression.Projection

#print axioms R110Compression.Projection.masked_shift_pullback
#print axioms R110Compression.Projection.shiftLeft_mul
#print axioms R110Compression.Projection.masked_mul_shift_fusion
#print axioms R110Compression.Projection.masked_output_phase
#print axioms R110Compression.Projection.masked_output_override_phase
#print axioms R110Compression.Projection.projectHoisted_eq_project
#print axioms R110Compression.Projection.project_phase
#print axioms R110Compression.Projection.projectHoisted_phase
#print axioms R110Compression.Projection.q3_high_projection
#print axioms R110Compression.Projection.q3_high_hoisted_projection
