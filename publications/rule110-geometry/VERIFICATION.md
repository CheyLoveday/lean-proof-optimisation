# Verification and redistribution record

## Implementation identity

| Item | Exact binding |
| --- | --- |
| Final submission | 549,153 bytes, SHA-256 `b50f94c80cd01da4a615598ea1a997eaa965cf7a89c3f42c7e5993b9735c5e54` |
| Locked specification | SHA-256 `b63901fc9a25db8ae45081a0a1a239523e44cd1650146284dd2ee2e3e0322da0` |
| Toolchain | Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Retained built object | `Submission.olean` SHA-256 `3d6768c923c1489cb8032114d8f60301b372a4dc502e3cb947bb09bedb163dc9` |
| Root | `Submission.impl_correct : ∀ n : Nat, Submission.impl n = caSpecN n` |
| Permitted axiom list | `propext`, `Classical.choice`, `Quot.sound` |

### Published check under Lean 4.33.1

The public proof record identifies the exact submission and locked spec hashes, the universal root, the permitted axiom list, and three zero exit codes from two Lean compilations and one bundled kernel check. The replay instructions include a fresh environment check and a command to print the root’s transitive axioms. [Public proof record](../../evidence/measurements/recovered/r110-practice.json) · [Replay commands](SUPPLEMENT.md#reproduction)

Fresh mode rechecks declarations using Lean’s bundled kernel. A separate kernel implementation has yet to verify the Halo Four root. The Rule 110 pulse receipts under Lean 4.35.0 concern a different proof package. [Lean 4.33.1 checker source](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean)

## Author-side scientific review

| Review pass | Outcome |
| --- | --- |
| Contribution and interpretation | The displacement and predecessor methods have prior literature. The paper states the exact pulse seed, the geometry-to-reconstruction arc and the architectural dependencies of the submitted program. It avoids a priority claim. |
| Mathematical claims and inference | The gating obstruction, phase injectivity, seam bijection, transfer weights and ordered collision count were re-derived against exact sources. Scope retains small rings, the width-zero exception, positive inverse-temperature direction and the two distinct probability ensembles. New statistical results have ordinary derivations and finite replay evidence. |
| Reproducibility and reporting | The 36 published rows agree with the historical projection in all shared measurement and identity fields. The public source set supports numerical reanalysis. It lacks moving-control bytes and does not establish exact reproduction of the historical benchmark or a fresh competition result. Fresh finite replays compare independent methods within one review workflow. |

## Distribution decision

The source, figures, specification, proof references and shared benchmark fields already exist in the public repository. This draft links to them and does not duplicate their bytes. The new manuscript, plot, exact finite replay and generated results are original synthesis or freshly derived from the verified Rule 110 truth table and published benchmark records. Rights and attribution follow the [existing notice](../../NOTICE.md). The published links and derived files are listed in the [paper manifest](SHA256SUMS) and [repository evidence manifest](../../evidence/manifest.json).

The placement and source identity come from SAIR’s public leaderboard. The case study and supplement cite that listing directly. [Official board](https://competition.sair.foundation/competitions/lean-kernel-challenge/leaderboard?problem=ca-rule110) · [Case study](../../case-studies/rule110/README.md#official-competition-results)

## Delivery checks

Two clean PDF builds with Tectonic 0.17.0, Matplotlib 3.10.9, librsvg 2.60.0 and Python 3.12.3 produced identical nine-page files. All pages and five figures were visually reviewed. The finite replay reproduced the retained results byte for byte. It rejected optimized Python and altered benchmark seeds, source and object identities, metric metadata and instruction records. The local link check covered 507 links in ten reader documents. External reachability was checked separately. The bibliography includes an accessible author-hosted copy of Wolfram’s article and retains its DOI.
