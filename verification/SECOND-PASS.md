# Second-pass proof and reader verification

## Mathematical review

The independent reviewer reconstructed the Mertens reindexing and the Rule 110 local and global proof steps. Both ordinary proofs passed. The review records its own exact examples, checked hashes and the scope of source correspondence. [Proof review](SECOND-PASS-PROOF-REVIEW.md)

The two finite controls regenerate their retained JSON. The Mertens control computes Möbius values through a divisor recurrence. The Rule 110 control uses the literal rule table and checks complete finite orbits on its listed widths.

```sh
python3 evidence/verification/second-pass/mertens_prime_window.py
python3 evidence/verification/second-pass/rule110-ring-widths.py
```

## Fresh reader test

A reviewer with a fresh context read the six strategies and answered two exercises with the answer page withheld. The reviewer derived the two-or-zero count for cyclic XOR by propagating from a fixed cut and checking closure. They also supplied the correct nested Lean constructors, identified which names stayed reachable after the substitution, and specified the bytes of the serialised correctness exports as the measurement.

The reviewer asked for a clearer indexed-row convention, explicit eligibility and disjointness for the Mertens pairs, and a more specific certificate-size question. The guide now states each of those conditions and explains the Möbius sign rule. The reviewer reread the three revisions with the answers still withheld and confirmed the original ambiguities were resolved. [Exercises](../methodology/STRATEGIES.md) · [Worked answers](../methodology/ANSWERS.md)

## Lean replay

| Package | Lean 4.35.0 result |
| --- | --- |
| Mertens | **FORMALISED.** The additive pairing lemma and its arbitrary-prime specialisation to the frozen `mertensSpec` passed all six checkers and the strict transitive axiom audit. [Manifest](manifests/mertens-prime-window-4.35.0.json) |
| Rule 110 | **FORMALISED** for five named roots. Generic displacement transport and least return, the frozen-spec iteration bridge, and exact cycles for widths 4 and 8 passed all six checkers and the strict transitive axiom audit. [Manifest](manifests/rule110-second-pass-4.35.0.json) |

The first Rule 110 build left an iteration congruence and a quotient-positivity goal unsolved. The repaired proof scripts discharged both under the same statements. The retry reached every named checker and confirmed cleanup. The native wrapper's supplementary upstream script reported its own inner sandbox disabled. odProof ran the separate checker stages inside its isolated Modal worker and validated their individual receipts. [First-build diagnostics](manifests/rule110-second-pass-first-build.txt) · [Campaign and repair record](manifests/second-pass-campaign.json)

The reviewer matched the exact Lean source statements and their definitions to the mathematics. Build, export and declaration coverage match those source hashes. The controller's automatic endpoint readback returned `unsupported-syntax` for these statements, and a separate protected-reference comparison was `NOT_REQUESTED`. [Source review](SECOND-PASS-PROOF-REVIEW.md)

Modal's meter reported **USD 0.05312199** in sandbox compute across all three terminated workers, including the first Rule 110 build. The campaign retains reservations for storage and transfer reconciliation. [Metered run records](manifests/second-pass-campaign.json)

The earlier width-256 theorem retains its historical proof and receipt. The width-parametric extension has its own proof package below. [Historical global-dynamics receipt](../evidence/verification/rule110/global-dynamics/receipt.json)

Hosted verification uses odProof controller `cecb980fe7c3c7573418027e3a7b05002fdda442` with Modal SDK 1.6.4 and Lean 4.35.0. The Mertens selection binds an existing prepared Mathlib dependency archive. The Rule 110 package uses Lean core and the frozen specification. The campaign uses the existing app, image and evidence volume. Its approved ceiling is USD 15. The controller checks source and resource selections against an offline preview, binds each new launch to a campaign reservation and acquires terminal receipts. Modal charges by resource and time, with Volume retention and transfer subject to their own rates. [odProof execution guide](https://github.com/CheyLoveday/odproof/blob/cecb980fe7c3c7573418027e3a7b05002fdda442/docs/MODAL_EXECUTION.md) · [Modal Sandbox resources](https://modal.com/docs/guide/sandbox-resources) · [Modal Volume documentation](https://modal.com/docs/guide/volumes)

## All-width Rule 110 proof

The compiler printed `exact_cycle (m : Nat) (hm : 3 ≤ m) : ExactCycle (seed m) 2 (6 * m)`. Here `seed` builds exactly `4 * m` indexed cells, with zero at site zero and the repeating `1110` background elsewhere. The shared `ExactCycle` definition asserts a positive return at time `6 * m` from the time-two row, rejects all smaller positive returns of that row, and rejects every positive return of the rows at times zero and one. It uses the frozen `stepRow`. The previously verified iteration correspondence connects it to `iterRow`. These definitions fix the theorem's meaning at the source boundary. [Elaborated output](manifests/rule110-all-widths-4.35.0-build.txt) · [Seed and theorem](../theorems/rule110/all-widths/Rule110AllWidths.lean) · [Cycle definition](../theorems/rule110/second-pass/Rule110SmallRings.lean)

The six checkers passed on the exact source bundle, with a strict axiom audit and confirmed Modal teardown. The endpoint check is source and printed-type correspondence. A separate protected-reference comparison was `NOT_REQUESTED`. The campaign record covers the build attempts and observed sandbox compute under the existing second-pass budget. [Hosted manifest](manifests/rule110-all-widths-4.35.0.json) · [Campaign evidence](manifests/rule110-all-widths-campaign.json)
