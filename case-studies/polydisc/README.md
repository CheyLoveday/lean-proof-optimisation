# Polynomial discriminant · Transport exact cancellation through a resultant computation

The trusted normal-resultant path repeatedly cancels a scaled leading coefficient and trims the resulting leading zeros. The fused function takes the same integer difference at the current coefficient. If this difference is zero, the fused function continues through the tail. If the difference is nonzero, trimming is complete and ordinary cancellation produces the rest of the coefficient list. Induction on the dividend, with cases on the divisor, gives equality for all input lists, including empty lists. [Fused cancellation theorem](../../evidence/theorem-sources/families/polydisc/fused-defs/FusedDefs.lean#L9-L35)

The equality transports through pseudo-remainder fuel and then normal-resultant fuel. The exact division, degree test, constant branch and `none` cases keep the same outcomes. The resulting equality is between the two `Option Int` computations for all pairs of coefficient lists. The locked discriminant also uses a fallback on paths outside the normal-resultant conditions. [Resultant transport](../../evidence/theorem-sources/families/polydisc/fused-defs/FusedDefs.lean#L72-L118) · [Locked discriminant](../../evidence/sources/specifications/polydisc/Spec.lean#L304-L325)

## Exact-value replay

**The fused version used more instruction references on both tested inputs, in both replay orders.** The December replay compared the normal-resultant reference with the fused helper on two degree-24 polynomials in the 15-bit coefficient band. Each closed target asserts equality to `some v` for the full signed integer `v`. An independent $47\times47$ Sylvester determinant supplies that integer. At input 19,337,098, the reference and fused exports with the same deliberately wrong integer both failed kernel replay. Separate compiled controls exercise `none` and `some 0`.

| Input | Replay order | Fused minus reference Ir | Absolute byte-identical reference-to-copy difference |
| ---: | ---: | ---: | ---: |
| 0 | 1 | +3,486,496 | 2,358,225 |
| 0 | 2 | +2,779,996 | 2,181,838 |
| 19,337,098 | 1 | +3,287,072 | 1,491,509 |
| 19,337,098 | 2 | +2,259,330 | 182,602 |

Each increase exceeds its paired copy difference. The profile counts Callgrind instruction references during target-declaration replay on Linux x86-64 with Lean 4.33.1. The fused target export also grew by 4,396 bytes at each input. Wall time and peak RSS were recorded separately. These observations apply to the two selected inputs and the recorded replay procedure. [Measurement receipt and exact integers](../../evidence/measurements/polydisc-exact/observation.json) · [All twelve replays](../../evidence/measurements/polydisc-exact/RESULTS.md) · [Frozen request and raw replay files](../../evidence/measurements/polydisc-exact/replay-files.zip)

## Separate generator transformation and finite probe

A second candidate replaces powers-of-two multiplication by natural shifts while forming each pseudo-random coefficient word. Word equality propagates through the coefficient bank and the generated polynomial. This supplies a universally checked source for the locked discriminant with the same downstream routine. Its retained local instruction effect stayed within the baseline variation. [Generator bridge](../../evidence/theorem-sources/families/polydisc/lcg-shift/Submission.lean#L16-L56) · [Historical proof records](../../evidence/verification/families/polydisc.json)

The earlier fused cancellation probe measured a particular normal-resultant target at $n=19{,}337{,}098$. The closed proposition certifies that its result is `some`, under the same expected Boolean in both arms. The **+0.112%** local instruction contrast lay within the same-export baseline span of **0.232%**. The target export separately grew by 7,849 bytes. This earlier probe leaves the resource effect inconclusive at its own target. [Finite target source](../../evidence/theorem-sources/families/polydisc/d1-targets/Targets.lean) · [Adverse and inconclusive observations](../../evidence/measurements/adverse-observations.json)
