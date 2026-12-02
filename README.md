# Lean Proof Optimisation

**Mathematical structure, verified computation and resource use in Lean 4.**

The Lean Kernel Workbench studies what a computation has to preserve, which work can be eliminated, and how the resulting proofs and programs use resources. Rule 110 supplies the flagship theorem package. Its local Boolean calculus yields global information about influence, extinction, periodic dynamics and predecessor counts. Arithmetic and combinatorial case studies test which ideas transfer to other computations.

## Mathematical results

- **Sharp influence and extinction.** At every depth on the infinite Rule 110 lattice, the input cone has left radius `ceil(2t/3)` and right radius `t`. Both endpoints are necessary. A single flip survives two steps for every infinite row. The bound lifts to the locked 256-cell dynamics, where an explicit pair coalesces at step three.
- **Exact periods on cyclic rows.** For a flip at site zero of the repeating `1110` background, Lean proves preperiod 2 and least period $6m$ on every width $4m$ with $m\ge3$. This gives period 384 at width 256. Lean also verifies the exceptional cycles at widths 4 and 8. [Proof and verification](theorems/rule110/RING-WIDTHS.md)
- **Exact predecessor counts.** Closed paths in a four-state labelled graph describe the cyclic predecessors. At every positive width their natural-valued trace counts the fibres, including multiplicity.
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

An exact theorem substitution cut the Permanent L5 and L6 correctness exports by **39.53%** and **39.17%** with paired historical receipts reporting byte-identical implementation exports. In the historical prime-counting comparison, the explicit disjunction proof had **44.26%** lower observed median whole-file wall time. The direct SHA-256 loop reduced local replay instructions by **7.97%** for one four-step target while increasing correctness-export bytes by **10.65%**. These observations measure different resources on different workloads. [Results and evidence](RESULTS.md)

The Lean Kernel Challenge supplied locked specifications and an experimental setting. The mathematical programme and proof-engineering methods extend beyond it. This snapshot records active research. Each theorem and measurement links to its evidence and scope. [Attribution and licences](NOTICE.md)
