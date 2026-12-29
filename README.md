# Lean Proof Optimisation

**Mathematical structure, verified computation and resource use in Lean 4.**

Flip site zero of the repeating `1110` background on a Rule 110 ring. At every width $4m$ with $m\ge3$, the resulting row enters a cycle after exactly two updates and its least period is $6m$. At width 256 the row at step two first returns at step 386. The proof identifies a three-step displacement, distinguishes its temporal phases and marks the position with a unique run of three zeros. Widths 4 and 8 have their own exact cycles. [Mathematical proof](theorems/rule110/RING-WIDTHS.md) · [Lean theorem](theorems/rule110/all-widths/Rule110AllWidths.lean#L153-L171) · [Hosted verification](verification/manifests/rule110-all-widths-4.35.0.json)

The Lean Kernel Workbench follows the same question through arithmetic, combinatorics and proof engineering. Which information suffices to prove the result, and what work can the implementation then eliminate?

## Start here

| Reader | Route |
| --- | --- |
| Read about Rule 110 | [Reader’s guide (PDF)](publications/rule110-geometry/reader-guide.pdf) · [Research paper (PDF)](publications/rule110-geometry/manuscript.pdf) · [Proofs and data](publications/rule110-geometry/README.md) |
| Find a theorem or Lean proof | [Theorem catalogue](THEOREMS.md#find-a-theorem-by-question) · [Lean crosswalk](verification/CLAIM-CROSSWALK.md) |
| Talk readers and speakers | [Six 90-second scripts](talks/README.md) · [Six-minute introduction](talks/six-minutes.md) · [Eighteen-minute research talk](talks/eighteen-minutes.md) |
| Verified transformations | [Eight case studies](THEOREMS.md#case-studies) and the [mathematical method](METHODOLOGY.md) |
| Performance and trade-offs | [Results](RESULTS.md), exact cohorts and [limitations](LIMITATIONS.md) |
| Lean engineering and contribution | [Methodology](METHODOLOGY.md) and [upstream contributions](CONTRIBUTIONS.md) |
| Evidence review | [Reproducibility](REPRODUCIBILITY.md) · [Live edition and release history](docs/LIVE-EDITION.md) · [First publication review](READINESS.md) |

[**Open the interactive overview**](https://cheyloveday.github.io/lean-proof-optimisation/) · [Parameter explorer](https://cheyloveday.github.io/lean-proof-optimisation/#explorer) · [Pareto comparisons](https://cheyloveday.github.io/lean-proof-optimisation/#pareto) · [Research games](https://cheyloveday.github.io/lean-proof-optimisation/#games) · [Overdog write-up](https://overdog.ai/work/lean-proof-optimisation/)

## Mathematical results

- **Sharp influence and extinction.** At every depth on the infinite Rule 110 lattice, the input cone has left radius `ceil(2t/3)` and right radius `t`. Both endpoints are necessary. A single flip survives two steps for every infinite row. The bound lifts to the locked 256-cell dynamics, where an explicit pair coalesces at step three.
- **Return times with spatial symmetry.** If $k$ updates shift a row by $s$ cells, the update commutes with rotations, and no intermediate phase can rotate back to the starting row, its least return time is $k d/\gcd(d,|s|)$, where $d$ is its least positive spatial period. The arithmetic deduction specialises the generic Lean displacement theorem. A worked program computes the spatial return from one substring search and a greatest common divisor. [Derivation](theorems/rule110/RING-WIDTHS.md#rows-with-spatial-symmetry) · [Executable example](theorems/rule110/rotation_example.py)
- **Exact predecessor counts.** Closed paths in a four-state labelled graph describe the cyclic predecessors. At every positive width their natural-valued trace counts the fibres, including multiplicity.
- **Carry-free partition counts.** A coefficient bound lets every row of the partition recurrence fit into one natural number. Lean proves that the packed evaluator recovers the specified count at every natural input. [Worked example](case-studies/partition/README.md#packed-coefficients-and-proof-form-control) · [odProof receipt](verification/manifests/packed-partition-4.35.0.json)
- **Arithmetic transport and obstruction.** An invariant step bridge extends to arbitrary iteration and permits exact readout. A phase change removes repeated normalisation. The reachable-image obstruction compiles under a fourth-parity law, with its affine-arithmetic formalisation still open.

[Rule 110 proofs and diagrams](theorems/rule110/README.md) · [Arithmetic results](theorems/arithmetic/README.md) · [Theorem catalogue](THEOREMS.md)

**Try a proof strategy.** Follow prime-multiple cancellation from a worked Mertens sum to its general statement, or use the Rule 110 pulse to learn how local displacement determines a period. Six worked strategies include exercises on new problems. [Mertens walkthrough](theorems/number-theory/PRIME-WINDOW.md) · [Rule 110 across widths](theorems/rule110/RING-WIDTHS.md) · [Strategy guide](methodology/STRATEGIES.md)

## What the measurements show

An exact theorem substitution cut the Permanent L5 and L6 correctness exports by **39.53%** and **39.17%** with paired historical receipts reporting byte-identical implementation exports. In the historical prime-counting comparison, the explicit disjunction proof had **44.26%** lower observed median whole-file wall time. The direct SHA-256 loop reduced local replay instructions by **7.97%** for one four-step target while increasing correctness-export bytes by **10.65%**. These observations measure different resources on different workloads. [Results and evidence](RESULTS.md)

Fusing polynomial cancellation and trimming preserved the normal resultant. In the exact-value replay, the **fused version used more instructions on both tested inputs**, in both replay orders. Each increase exceeded its paired byte-identical copy difference. [Exact-value case study](case-studies/polydisc/README.md#exact-value-replay) · [Measurement receipt](evidence/measurements/polydisc-exact/observation.json)

The Lean Kernel Challenge supplied locked specifications and an experimental setting. The mathematical programme and proof-engineering methods extend beyond it. This snapshot records active research. Each theorem and measurement links to its evidence and scope. [Attribution and licences](NOTICE.md)
