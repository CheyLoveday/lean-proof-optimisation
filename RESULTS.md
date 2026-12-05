# Measured optimisation and adverse results

[Explore the measured Pareto frontiers](https://cheyloveday.github.io/lean-proof-optimisation/#pareto) · [Rule 110 parameter-sweep data and measurement scope](docs/INTERACTIVE-EVIDENCE.md)

Every row is scoped to the stated input, cohort, instrument and summary statistic. The first six rows are separate historical study blocks rather than entries in a common ranking.

| Intervention | Historical result | Boundary and evidence |
| --- | --- | --- |
| Rule 110 Halo4 | 2,816,358 → 1,756,219, **37.64% lower** | Sum of displayed instruction medians in two hosted public-practice records. The Halo4 record names the candidate, with uploaded-byte digest unavailable. [Practice receipt](evidence/measurements/recovered/r110-practice.json) |
| Mertens odd-half cancellation | 6,986,856,160 → 2,774,904,278 `Ir`, **60.28% lower** | Six fixed local Callgrind cases. [Four-way comparison](evidence/measurements/recovered/mertens-fourway.json) |
| Permanent uniform support DFS | 115,662,579,764 → 32,692,943,039 ns, **71.73% lower**. Maximum RSS 8,181,352 → 2,382,944 KiB, **70.87% lower**. | Summed wall and maximum per-case replay-window RSS in two complete 15-case local runs, one observation per arm and input. [Three-way comparison](evidence/measurements/recovered/permanent-threeway.json) |
| Permanent L5/L6 theorem substitution | **39.53%** and **39.17%** fewer correctness-export bytes | Exact named roots. Each removes 240 `Int` and 131 `Lean.Omega` receipt records. Paired implementation identity is historical. [Original export evidence](findings/permanent.md) |
| Prime-count explicit constructors | **44.26%** lower median wall and **65.71%** lower tactic time | Whole Lean compiler process and its tactic profile. Four A and two B calls have unequal counts and material baseline spread. [Ordinary and traced calls](findings/primecount.md) |
| SHA-256 direct traversal | **7.97%** lower median replay `Ir` and **10.65%** larger correctness export | One four-step target, two calls per arm in A/B/B/A order. The export acts at a separate scope. [Replay and byte evidence](findings/sha256.md) |

![Four panels showing resource changes with separate units and case scopes](figures/rendered/replay-resource-effects.svg)

## Pareto frontiers

Within one comparable cohort and selected objective vector, a point dominates another only if every included cost is no larger and at least one is lower. The figure preserves separate cohorts and does not estimate missing axes.

- **Mertens** compares local Callgrind `Ir`, native replay RSS and peak target-export bytes for the matched six inputs. The two odd-tail candidates and the full-range shortcut are nondominated in that reported vector. The small difference between the two odd-tail instruction totals falls inside same-export variation.
- **Permanent** compares summed wall time, maximum RSS and comparator export bytes. Uniform support dominates the dimension-16-only candidate. The baseline remains on the three-axis frontier because its export is smaller.
- **SHA-256** has two nondominated points because the order reverses between replay instructions and export size.

![Separate resource frontiers for Mertens, Permanent and SHA-256](figures/rendered/pareto-frontiers.svg)

[Exact objectives and missing axes](evidence/EXPERIMENT-SCOPE.md#comparable-resource-frontiers)

## Failed or adverse approaches

The exact-value polynomial discriminant comparison found that the fused resultant helper used more replay instruction references at both inputs, 0 and 19,337,098, in both orders. Each increase exceeded the paired byte-identical A/A difference. The fused export grew by 4,396 bytes at each input. The replay checks the full signed integer returned by the helper. [Exact-value case](case-studies/polydisc/README.md#exact-value-replay) · [Twelve recorded replays](evidence/measurements/polydisc-exact/RESULTS.md)

Packed SHA-256 state increased instructions in the retained one-step probe. Shared Fibonacci odd doubling cost more on the tested workload. The sign of the Partition proof rewrite's wall change reversed when order reversed. Permanent's fully packed proof passed, and its local evaluator completed ten of fifteen cases. A fallback that packs through width six completed all fifteen. A separate scheduling variant became slower. Rule 110 contains resource-failed, incremental and compound variants before and after 046 and Halo4. [Packed table and fallback](case-studies/permanent/README.md#packed-table-and-fallback) · [Initial adverse observations](docs/LIMITATIONS.md) · [Rule 110 lineage](case-studies/rule110/README.md) · [Experiment registry](evidence/experiment-registry.jsonl)

The dependency graph illustrates why a small proof change can move certificate size independently of computation. The graph uses rich named declarations, while the receipt census uses the historic record kinds. [Graph method](methodology/dependency-optimisation/README.md)

![Permanent L5 and L6 declaration closure before and after an equivalent lemma substitution](figures/rendered/dependency-permanent.svg)
