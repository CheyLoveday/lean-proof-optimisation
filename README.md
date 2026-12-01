# Lean Proof Optimisation

**Mathematical structure, verified computation and resource use in Lean 4.**

The Lean Kernel Workbench studies what a computation has to preserve, which work can be eliminated, and how the resulting proofs and programs use resources. Rule 110 supplies the flagship theorem package. Its local Boolean calculus yields global information about influence, extinction, periodic dynamics and predecessor counts. Arithmetic and combinatorial case studies test which ideas transfer to other computations.

## Mathematical results

- **Sharp influence and extinction.** At every depth on the infinite Rule 110 lattice, the input cone has left radius `ceil(2t/3)` and right radius `t`. Both endpoints are necessary. A single flip survives two steps for every infinite row. The bound lifts to the locked 256-cell dynamics, where an explicit pair coalesces at step three.
- **Exact cyclic dynamics and inverse counts.** One specified 256-cell travelling defect has preperiod 2 and least period 384. Closed paths in a four-state labelled graph describe the cyclic predecessors. At every positive width their natural-valued trace counts the fibres, including multiplicity.
- **Arithmetic transport and obstruction.** An invariant step bridge extends to arbitrary iteration and permits exact readout. A phase change removes repeated normalisation. The reachable-image obstruction compiles under a fourth-parity law, with its affine-arithmetic formalisation still open.

[Rule 110 proofs and diagrams](theorems/rule110/README.md) · [Arithmetic results](theorems/arithmetic/README.md) · [Theorem catalogue](THEOREMS.md)

**Try a proof strategy.** Follow prime-multiple cancellation from a worked Mertens sum to its general statement, or use the Rule 110 pulse to learn how local displacement determines a period. Six worked strategies include exercises on new problems. [Mertens walkthrough](theorems/number-theory/PRIME-WINDOW.md) · [Rule 110 across widths](theorems/rule110/RING-WIDTHS.md) · [Strategy guide](methodology/STRATEGIES.md)

## Start here

| Reader | Route |
| --- | --- |
| Mathematics | [Find a theorem by question](THEOREMS.md#find-a-theorem-by-question) and the [Lean crosswalk](verification/CLAIM-CROSSWALK.md) |
| Verified transformations | [Eight case studies](THEOREMS.md#case-studies) and the [mathematical method](METHODOLOGY.md) |
| Performance and trade-offs | [Results](RESULTS.md), exact cohorts and [limitations](LIMITATIONS.md) |
| Lean engineering and contribution | [Methodology](METHODOLOGY.md) and [upstream contributions](CONTRIBUTIONS.md) |
| Evidence review | [Reproducibility](REPRODUCIBILITY.md), [selection record](SELECTION.md) and [release readiness](READINESS.md) |

## What the measurements show

An exact theorem substitution cut the Permanent L5 and L6 correctness exports by **39.53%** and **39.17%** with paired historical receipts reporting byte-identical implementation exports. In prime counting, fixed disjunction constructors cut observed median whole-file wall time by **44.26%**. The direct SHA-256 loop reduced local replay instructions by **7.97%** for one four-step target while increasing correctness-export bytes by **10.65%**. These observations measure different resources on different workloads. [Results and evidence](RESULTS.md)

The Lean Kernel Challenge supplied locked specifications and an experimental setting. The mathematical programme and proof-engineering methods extend beyond it. Historical evidence, current qualification, and publication readiness have separate records. The snapshot remains under review. [Attribution and licences](NOTICE.md)
