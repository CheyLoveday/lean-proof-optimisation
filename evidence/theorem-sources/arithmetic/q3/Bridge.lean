import Fusion

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

namespace FusedH3

open R110Mul2Probe

private theorem K_bridge : Trial.K = R110P256.K := rfl
private theorem C1_bridge : Trial.C1 = R110P256.C1 := rfl
private theorem C2_bridge : Trial.C2 = R110P256.C2 := rfl

private theorem laneRep_bridge : Trial.laneRep = R110P256.laneRep := by
  rw [R110P256.pack_laneRep]
  decide

private theorem laneIndex_bridge : Trial.laneIndex = R110P256.laneIndex := by
  rw [R110P256.pack_laneIndex]
  decide

private theorem laneMask32_bridge : Trial.laneMask32 = R110P256.laneMask32 := by
  rw [R110P256.laneMask32_eq_pack]
  decide

private theorem packedArg_bridge (seed start : Nat) :
    Trial.packedArg seed start = R110P256.packedArg seed start := by
  unfold Trial.packedArg R110P256.packedArg
  rw [laneRep_bridge, laneIndex_bridge, K_bridge]

private theorem mix_bridge (x : Nat) :
    Trial.mixSparsePacked x = R110P256.mixSparsePacked x := by
  unfold Trial.mixSparsePacked R110P256.mixSparsePacked
  unfold R110P256.finalMixed R110P256.secondMasked R110P256.firstMixed R110P256.firstMasked
  rw [laneMask32_bridge, laneRep_bridge, C1_bridge, C2_bridge]
  simp only [Nat.xor_eq, Nat.land_eq, Nat.shiftRight_eq', Nat.mul_eq]

private theorem seed_mixer_bridge (seed : Nat) :
    Trial.mixSparsePacked (Trial.packedArg seed 0) =
      R110P256.mixSparsePacked (R110P256.packedX seed 0) := by
  calc
    Trial.mixSparsePacked (Trial.packedArg seed 0) =
        R110P256.mixSparsePacked (Trial.packedArg seed 0) := mix_bridge _
    _ = R110P256.mixSparsePacked (R110P256.packedArg seed 0) := by rw [packedArg_bridge]
    _ = R110P256.mixSparsePacked (R110P256.packedX seed 0) := by
      rw [R110P256.packedArg_eq_packedX]

private theorem mask_bridge : overrideMask = R110P256.mask256 ^^^ 3 := by decide

private theorem projected_mix_bridge (seed : Nat) :
    (R110P256.finalMixed (R110P256.packedX seed 0) >>> 31 &&& R110P256.laneRep) =
      R110P256.mixSparsePacked (R110P256.packedX seed 0) := rfl

/-- The exact recorded raw mixer is the canonical `R110P256` final mixer. -/
theorem rawMixed_eq_finalMixed (seed : Nat) :
    rawMixed seed = R110P256.finalMixed (R110P256.packedX seed 0) := by
  simp only [rawMixed, R110P256.finalMixed, R110P256.secondMasked,
    R110P256.firstMixed, R110P256.firstMasked, Trial.packedArg, R110P256.packedX,
    laneRep_bridge, laneIndex_bridge, laneMask32_bridge, K_bridge, C1_bridge, C2_bridge,
    Nat.xor_eq, Nat.land_eq, Nat.shiftRight_eq', Nat.mul_eq]

/-- Both initializers become the same after the proved first-stage fusion. -/
theorem initFusedH3_eq_initH3 (seed : Nat) : initFusedH3 seed = initH3 seed := by
  have hfirst := fused_first_extraction (rawMixed seed)
  rw [rawMixed_eq_finalMixed] at hfirst
  simp only [Nat.land_eq, Nat.shiftRight_eq'] at hfirst
  simp only [initFusedH3, initH3, gatherH3, Nat.land_eq, Nat.shiftRight_eq', Nat.mul_eq]
  rw [rawMixed_eq_finalMixed, seed_mixer_bridge, hfirst, projected_mix_bridge,
    Nat.and_assoc, show outputMask &&& overrideMask = overrideMask by decide, Nat.lor_eq]

/-- Initialization by the ordinary h=3 gather gives the canonical packed
one-block state whenever the seed is in range. -/
theorem initH3_eq_initState (seed : Nat) (hs : seed < 2 ^ 32) :
    initH3 seed = R110P256.initState seed := by
  unfold initH3
  rw [R110P256.initState_eq, R110P256.packedArg_eq_packedX, seed_mixer_bridge,
    R110P256.mixedIso_word seed 0 hs (by decide), gatherH3_iso, mask_bridge,
    R110WideProof.gather_iso, Nat.land_eq, Nat.lor_eq]

/-- Universal initializer correspondence for the fused target. -/
theorem initFusedH3_eq_initState (seed : Nat) (hs : seed < 2 ^ 32) :
    initFusedH3 seed = R110P256.initState seed :=
  (initFusedH3_eq_initH3 seed).trans (initH3_eq_initState seed hs)

private theorem evolve_bridge (t m : Nat) : Trial.evolve t m = R110P256.evolve t m := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    change Trial.evolve t (Trial.evolveStep m) = R110P256.evolve t (R110P256.evolveStep m)
    rw [show Trial.evolveStep m = R110P256.evolveStep m from rfl, ih]

/-- The fused implementation differs from the proved reference only in the
initializer, which is identified above. -/
theorem implFusedH3_eq_reference (n : Nat) :
    implFusedH3 n = R110P256.impl n := by
  unfold implFusedH3 R110P256.impl
  have hs : caSeed n < 2 ^ 32 := Submission.BatchProof.caSeed_lt_two_pow32 n
  rw [initFusedH3_eq_initState (caSeed n) hs, evolve_bridge]

/-- Universal correctness for the exact fused-h=3 target. -/
theorem implFusedH3_correct (n : Nat) : implFusedH3 n = caSpecN n :=
  (implFusedH3_eq_reference n).trans (R110WideProof.impl_correct n)

#print axioms planeMask_eq_shift
#print axioms shifted_first_product_shift
#print axioms fused_first_extraction
#print axioms initFusedH3_eq_initState
#print axioms implFusedH3_correct

end FusedH3
