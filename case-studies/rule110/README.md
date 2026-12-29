# Rule 110 · from exact evolution to cheaper replay

Rule 110 updates a binary row by a three-cell local rule. The [mathematical theorems](../../THEOREMS.md) separate global dynamical structure, finite orbit claims and representation transport. The implementation studies use the same distinction. An exact iteration bridge permits a representation change throughout an evolution. The instruction effect is measured separately for the complete candidate that uses the bridge.

[Read the paper and supplement](../../publications/rule110-geometry/README.md) · [Official competition results](#official-competition-results) · [Local benchmark comparisons](#exact-source-linux-comparisons)

## Representation changes and proof

The retained lineage passes from a byte-tree initialiser through reverse gather and modular folded windows to moving phases and four-generation updates. The programme also retained complement-pair, radix, spelling and sharing probes. The [experiment registry](../../evidence/experiment-registry.jsonl) preserves the parent edges and selection evidence. The [branch candidate census](../../evidence/measurements/recovered/candidate-lineage-coverage.json) records parallel branches and remaining intake leads.

The complete [046 implementation](../../evidence/sources/rule110-experiments/046/Submission.lean) uses a modular-fold construction. Later [051](../../evidence/sources/rule110-experiments/051/Submission.lean), [052](../../evidence/sources/rule110-experiments/052/Submission.lean) and [054](../../evidence/sources/rule110-experiments/054/Submission.lean) sources record further representation and dispatch choices. In [Halo4](../../evidence/sources/rule110-experiments/halo4/Submission.lean), finite-width blocks carry the neighbour data needed for four updates. The verified [block relation](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6958-L6963) identifies one block update on an encoded row with four specification steps. The wrapper then accounts for the remainder and returns the specification encoding. The retained proof gate covers the universal declaration `Submission.impl_correct` against the [locked specification](../../evidence/theorem-sources/rule110/Spec.lean). [Proof and source identities](../../evidence/measurements/recovered/r110-practice.json)

## Hosted public practice

Runs 1380 and 1393 display three successful groups on the same inputs with two, four and eight transitions.

| Input | Steps | 046 run 1380 median instructions | Halo4 run 1393 displayed median |
|---:|---:|---:|---:|
| 12,551,916,119 | 2 | 693,162 | 533,046 |
| 18,550,129,185 | 4 | 874,543 | 561,638 |
| 34,820,276,714 | 8 | 1,248,653 | 661,535 |
| **Sum** | | **2,816,358** | **1,756,219** |

The displayed sum decreased by **37.64%**. The original 1380 record supplies all nine instruction attempts. The 1393 view supplies only the medians, group completions and repetitions. The displayed candidate name and owner attribution associate 1393 with Halo4. The receipt lacks an uploaded digest, revision and evaluator contract. The local checked source identity is separate. The displayed overall peak rose from 89.0 MiB to 127.7 MiB, a pipeline observation distinct from per-target replay RSS. [1380 receipt](../../evidence/measurements/recovered/r110-practice/1380.json) · [1393 receipt](../../evidence/measurements/recovered/r110-practice/1393.json) · [1393 transcript](../../evidence/measurements/recovered/r110-practice/source-transcript.txt)

The earlier 028 and 032 records supply further practice totals. The unnumbered 028 display lacks a confirmed evaluator binding. Read those observations as a historical record of the search. [Older practice trail](../../evidence/measurements/recovered/r110-practice-trail.json)

## Official competition results

SAIR lists Overdog.ai at **19th of 66** on the real-time board with **3,563,006 instructions** and **3rd of 60** on the extended board with **47,059,672 instructions**. Both entries report the same 549,153-byte source and SHA-256 `b50f94c80cd01da4a615598ea1a997eaa965cf7a89c3f42c7e5993b9735c5e54`. That digest matches the frozen [Halo Four source](../../evidence/sources/rule110-experiments/halo4/Submission.lean). The earlier practice run 1393 has its own receipt without a source digest. [SAIR Rule 110 leaderboard](https://competition.sair.foundation/competitions/lean-kernel-challenge/leaderboard?problem=ca-rule110) · [Paper supplement](../../publications/rule110-geometry/SUPPLEMENT.md#matched-performance-and-competition-evidence)

## Exact-source Linux comparisons

The six-case Callgrind comparisons below use two independent instruction repeats per arm, with byte-identical A/A reference exports.

| Pair | Baseline repeat totals | Intervention repeat totals |
|---|---:|---:|
| 046 → 052 | 5,540,375 / 5,540,923 | 3,596,878 / 3,596,929 |
| 051 → 052 | 3,968,370 / 3,968,845 | 3,594,894 / 3,597,020 |
| 052 → 054 | 3,597,262 / 3,595,010 | 3,588,389 / 3,590,166 |
| 046 → 054 | 5,543,254 / 5,544,244 | 3,589,416 / 3,587,471 |

![Rule 110 hosted practice and local Linux exact-source pair measurements on separate panels and scales](../../figures/rendered/optimisation-rule110-evolution.svg)

Each row comes from a different matched block. The 054 improvement against 052 is small and both arms remain above the historical six-case three-million target in that local harness. Candidate proof checking, per-case computations and the target threshold have separate acceptance meanings. [Full samples and input export hashes](../../evidence/measurements/recovered/r110-linux-pairs.json)

The independent Halo4 singleton harness used an available moving-frame control. In that pair Halo4 reduced the mean of six-case `Ir` totals by 2.79%, while both two-step cases regressed in both repetitions. The comparison lacks the control's source bytes in this release package and used a different harness from the 052 and 054 pairs. [Singleton control samples](../../evidence/measurements/recovered/r110-halo4-local.json)

## Adverse and resource outcomes

The Apple frontier screens retain probe results and A/A variation. Shared lets and wide-seed variants sometimes increased cost, even with a successful target equality. A wide97 preparation failed before any measurement, while a separately prepared wide97 probe was measured and regressed in its retained comparisons. A failed prepared-argument wrapper also has no instruction sample. The historical 046 gate distinguishes current scoped acceptance from missing original archive paths. [Wide97 failure](../../evidence/measurements/recovered/r110-052-search-rejected-wide97.json) · [Apple seed screen](../../evidence/measurements/recovered/r110-052-search-seed.json) · [Failed wrapper](../../evidence/measurements/recovered/r110-050-budget-failed-wrapper.json)
