# Experiment registry and measurement scope

The [experiment registry](experiment-registry.jsonl) retains all 83 original Open Math OS comparison rows, including the 74 designated as benchmark-eligible. It adds 102 historical receipt-level observations and explicitly unrun or blocked records. The first 83 include 50 Rule 110 edges and 33 comparisons across seven other problems. Some new rows qualify an existing comparison edge from a more precise receipt. Record counts therefore describe the inventory and its annotations.

The [branch census](measurements/recovered/candidate-lineage-coverage.json) covers 41 research branch tips, including branches outside the consolidated ancestry. It records terminal differences in candidate file identities and flags them as separate intake leads. Source digests on the original rows were checked against the Workbench provenance mirror when the file was present. The retained candidate edges describe implementation descent, including copy controls, probes and adverse changes. Eligibility means a pair was available to qualify on a selected toolchain.

## How to read a row

- `experiment_id` is stable. `problem` identifies the research family.
- `status` records the present evidence scope. `MEASURED` means a bounded observation can be inspected. Outcomes such as regression and rejection remain separate fields. `NOT_RUN` on an inventory edge means this publication did not qualify a portable measurement for it. `verification_status` preserves the donor label independently.
- `baseline` and `intervention` identify the exact source where available. `public_path` points into this checkout. Donor paths serve as provenance. The `donor_origins` records in each portable receipt bind the source revision, path, SHA-256 and byte length.
- `measurement_scope` names the stage, cohort and relevant repetition rule. `evidence_paths` locates the portable evidence. `metrics` lists explicit endpoints and units. For positive baseline values the percentage is `100 × (intervention − baseline) / baseline`.
- The registry leaves absent samples unavailable. It preserves native and instrumented observations, failed setup and wrong-output controls at their respective boundaries.

The historical data bind Lean 4.33.1 where the receipts identify it. This review recomputed quantities from retained records without executing Lean or collecting new performance samples. See the [initial evidence claims](../docs/CLAIMS.md) and the [Rule 110 evolution case](../case-studies/rule110/README.md).

## Measurement boundaries

The December polynomial discriminant replay adds a bounded record outside the original 83 comparison rows. Both implementations certify the exact signed result of the normal-resultant helper at two fixed inputs. Each input has two replay orders with a byte-identical reference copy. The reported increases in Callgrind instruction references apply to these declaration replays. The hosted wall and peak RSS samples are separate measurements. [Exact-value case](../case-studies/polydisc/README.md#exact-value-replay) · [All recorded samples](measurements/polydisc-exact/RESULTS.md)

| Objective | Observation and interpretation |
| --- | --- |
| Elaboration | Prime count records whole-file wall time, child CPU and Lean profiler phases. The ordinary A and B counts are unequal. The traced calls stay separate. |
| Proof construction | Proof source changes and phase output describe the elaborator's work. Readability remains a review judgement. |
| Implementation dependencies | Exact named-root exports and paired identity receipts bind the Permanent controls. |
| Correctness dependencies | Named declarations, receipt census and export bytes have different units and grouping. |
| Independent checker resources | A checker exit covers its recorded proof. A resource claim requires a separate checker time or memory receipt. The principal retained repeat cohorts measure computation or elaboration. |
| Computation replay | Native wall, native replay-window RSS, software Callgrind `Ir` and Apple task instructions refer to separate instruments and stages. |
| Hosted practice and formal evaluation | Practice uses its specified public inputs, groups and display fields. A formal submission receipt and official result require their own evidence. |

## Comparable resource frontiers

For a fixed cohort and a declared vector of losses, an observation is dominated when another is weakly smaller in every included dimension and strictly smaller in at least one. The portfolios below use observed endpoints. Noise, missing dimensions and incomplete arms remain outside these dominance statements.

- **Mertens.** Three dimensions use summed six-case local Callgrind `Ir`, maximum native replay RSS and maximum per-case target export bytes. The two odd-tail candidates and the full-range shortcut are nondominated in that scoped vector. The `Ir` difference between the odd-tail variants is about 0.05%, smaller than the observed same-export variation. Universal correctness-export bytes are unavailable for this cohort. [Four-way data](measurements/recovered/mertens-fourway.json)
- **Permanent.** The uniform support candidate dominates the dimension-16-only candidate on summed wall, maximum RSS and full comparator export bytes. The baseline remains nondominated in that three-objective cohort because its export is smaller. The uniform support candidate is the sole nondominated point on the wall/RSS projection. Independent runs each have one sample per case. The matched worst-target replay is a separate experiment with three repetitions per arm. [Three-way data](measurements/recovered/permanent-threeway.json) · [Single-target data](measurements/recovered/permanent-worst-target.json)
- **SHA-256.** The zipped and direct forms are both nondominated in the two-objective pair of median local replay `Ir` and full correctness-export size. The `Ir` reduction and export growth are measured on separate boundaries for these exact sources. [Replay and export data](measurements/sha256-replay.json)

The [frontier figure](../figures/rendered/pareto-frontiers.svg) displays separate scales for those comparison sets. No global resource ranking follows.

## Open archive coverage

The registry is complete for the frozen 83-edge inventory and the portable recovery slice documented here. Additional branches contain original logs, unsupported or bound-specific probes and experiments whose benchmark dependencies are outside this release tree. A registered archive identity does not imply the corresponding raw bytes are publicly available. The donor ledger identifies [bulk archive retrieval](measurements/recovered/bulk-raw-retrieval-gap.json) and [controlled cross-version qualification](measurements/recovered/publication-controlled-benchmark-pending.json) separately. Historic tool and source hashes are retained where available. Reproducing a new benchmark still requires the original target construction and a qualified execution environment.
