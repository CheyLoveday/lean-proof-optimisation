# Live edition and release history

[Interactive overview](https://cheyloveday.github.io/lean-proof-optimisation/) · [Theorem guide](../THEOREMS.md) · [Results](../RESULTS.md) · [Overdog write-up](https://overdog.ai/work/lean-proof-optimisation/)

The live edition opens with the Rule 110 theorem. On a ring of width $4m$ with $m\ge3$, flipping site zero of the repeating `1110` row gives exact preperiod two and least period $6m$. The proof handles widths 4 and 8 separately. The overview also lets readers follow how finite searches identify patterns and inspect which generated programs have measured resource costs. [Mathematical proof](../theorems/rule110/RING-WIDTHS.md) · [Lean correspondence](../verification/CLAIM-CROSSWALK.md) · [Hosted verification](../verification/manifests/rule110-all-widths-4.35.0.json)

## Editions

| Date | Record |
| --- | --- |
| 2 December 2026 | The owner approved public redistribution of the selected material and the theorem-first portfolio was published. The archived review records 286 checksums and 869 relative destinations checked for that edition. [First publication review](../READINESS.md) · [Published revision](https://github.com/CheyLoveday/lean-proof-optimisation/tree/0a8f30ba3db67eb38b88eccb1f3433694f17767f) |
| 2 December 2026 | The public overview added the Rule 110 parameter explorer and five Pareto cohorts, followed by three research games and an independent cell-by-cell check of the finite model outputs. [Overview revision](https://github.com/CheyLoveday/lean-proof-optimisation/commit/3d22dd9114587b3e9456ae0c92c0f41dd9e0e05e) · [Games and finite review revision](https://github.com/CheyLoveday/lean-proof-optimisation/commit/d58d1eabc5544a5f7068a151ebf63a7471cf03af) |
| 5 December 2026 | The live review put the theorem and proof link at the top of the overview, added links to individual configurations and comparisons, and recalculated the displayed resource vectors from the retained samples and receipts. The underlying proofs, measurement files and independent finite-check receipt retain their original bytes. [Current source and checks](INTERACTIVE-EVIDENCE.md) · [Pages deployments](https://github.com/CheyLoveday/lean-proof-optimisation/deployments/github-pages) |
| 5 December 2026 | The packed Partition theorem and two-input exact-value polynomial discriminant replay joined the public evidence. Fusion used more replay instructions on both inputs. [Partition proof and receipt](../case-studies/partition/README.md#packed-coefficients-and-proof-form-control) · [Exact-value replay and receipt](../case-studies/polydisc/README.md#exact-value-replay) |

## Evidence and scope

- The sweep generated 1,056 Lean configurations. The historical Python model reported 26,400 finite matches across 25 inputs per configuration, subsequently cross-checked with a cell-by-cell reference. [Finite-check receipt](../evidence/verification/rule110/sweep-reference-review.json)
- Two local Lean 4.33.1 rounds selected 40 configurations and retained 360 replays. Those rounds measured wall time and peak replay memory. The five observed Pareto frontiers are limited to their respective measured cohorts and objectives. [Public samples and Pareto scope](INTERACTIVE-EVIDENCE.md)
- The public-file checker recalculates the resource comparisons and checks their source binding. The game and browser checks exercise the reader interface. Mathematical proof, historical verification, finite checks and live deployment have separate records. [Reproduction commands](../REPRODUCIBILITY.md) · [Integrity manifest](../evidence/SHA256SUMS)

The 5 December review verified 308 checksums and 900 relative destinations in 56 Markdown documents. Chrome exercised both shared evidence routes, all 13 game rounds, keyboard navigation and the narrow layout at 320 pixels. The proof and results links also worked with JavaScript disabled.

The established research programme continues through separately qualified results. Open obligations include the Lean formalisation of the affine fourth-parity law and independent replay of portions of the historical corpus. The original rights reservation and attributed upstream terms apply. [Limitations](../LIMITATIONS.md) · [Attribution and rights](../NOTICE.md)
