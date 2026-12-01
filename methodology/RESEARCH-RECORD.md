# Research reconstruction record

The input is the Workbench consolidation commit `3a2850cd2bb9408623e11089f120c19f58b46844`. The earlier private publication snapshot `162447149aacb2dc2f6c237748a0f358b762b71b` provides the existing public-reader documents and eight exports. The read-only Workbench mirror has 41 branch tips and 333 reachable commits at intake. The [corpus register](../evidence/corpus-refs.tsv) records every branch tip and its relation to the consolidation pin. A branch tip in that register establishes search availability. Declaration-level coverage is recorded by the [theorem registry](../evidence/theorem-registry.jsonl).

## Dependencies and outputs

| Wave | Input and decision | Review surface |
| --- | --- | --- |
| 1. Mathematics | Search the consolidated tree and branch-only history. Freeze the statement, domains and Lean declaration. Keep exact source hashes, historical audit identities and explicitly missing closure or replay evidence. | [Theorems](../THEOREMS.md), [claim-to-Lean crosswalk](../verification/CLAIM-CROSSWALK.md), [selection matrix](../SELECTION.md) |
| 2. Experiments | Match exact arms, metrics, inputs and controls before including a result. Separate complete cohorts, partial runs and missing axes. | [Results](../RESULTS.md), [experiment registry](../evidence/experiment-registry.jsonl) |
| 3. Methodology | Extract representation, proof and measurement obligations from the surviving claims and counterexamples. | [Method](../METHODOLOGY.md), [experiment template](EXPERIMENT-TEMPLATE.md) |
| 4. Contributions | Use frozen public PR metadata, source diffs and near-source receipts. Preserve the contributor and maintainer boundaries. | [Contributions](../CONTRIBUTIONS.md), [skill assessment](contribution-framework/README.md) |
| 5. Integration | Combine the earlier outputs, retain v1 evidence, inspect the rendered readers and check the resulting staged tree. | [Reader entry](../README.md), [reproduction](../REPRODUCIBILITY.md), [readiness](../READINESS.md) |

## Skill application

The installed ODSkills package was `0.1.0-experimental.hc3681b0472f8`. The source and evaluation for the proposed contribution changes are recorded separately in the contribution assessment.

| Skill and material | Input and action | Output or open obligation |
| --- | --- | --- |
| `plan-development-work`, wave and review templates | Map the five requested waves to file owners and real prerequisites. Run separate mathematics, cross-family and measurement lanes against a shared read-only donor mirror. | This dependency record and the [readiness report](../READINESS.md). The theorem and measurement rows are composed only after their evidence owners return. |
| `write-lean-proofs`, proof-form and Lamport references | Freeze actual theorem signatures and retain the original mathematics-to-Lean obligations. Select exact source modules and named roots for a separate new-toolchain package. | [Crosswalk](../verification/CLAIM-CROSSWALK.md) and [replay plan](../verification/replay-plans/README.md). Original proof bytes are retained. Newly claimed proof closure requires its own check. |
| `audit-lean-correspondence`, semantic checks | Compare bounded ring and finite-word statements with the Lean binders, plus conditional versus unconditional arithmetic claims. Separate static correspondence, historical build/axioms and new replay. | [Theorem scopes](../THEOREMS.md) and per-row status. The abstract affine contradiction keeps the arithmetic coefficient obligation open. |
| `audit-computational-evidence`, predicate and coverage checks | Match frozen Rule 110 finite scopes, benchmark inputs and source/run digests. Distinguish a bounded orbit, a sampled resource result and a universal statement. | [Experiment evidence](../evidence/EXPERIMENT-SCOPE.md) and limits on finite controls and cross-cohort comparisons. |
| `profile-lean-kernel`, checker boundaries | Inspect target replay, export bytes, elaboration, importer measurements and the DZQ allocator abort. Keep separate units and scope, and retain failed stages. | [Results](../RESULTS.md) and the [integration case](../CONTRIBUTIONS.md#dzq-integration-follow-up). |
| `select-code-tests`, boundary and long-running notes | Select digest, reader-link, data-reduction and adverse controls. Separate these from independently checked Lean coverage and scoped provider execution. | [Reproduction](../REPRODUCIBILITY.md) and [verification manifests](../verification/manifests/). |
| `review-code-change` | Provide the bounded review surface, including hypothesis and evidence fidelity, public accessibility and reproducibility. The review status follows the review of the actual candidate. | [Readiness](../READINESS.md). |
| `derive-structural-invariants`, source and quotient contracts, and `lamport-plus`, proof and evidence guides | Trace the local Rule 110 identities through reachable-image and arbitrary-iteration bridges, with separate recoverability and arithmetic preconditions. | [Flagship mathematics](../theorems/rule110/README.md), [arithmetic](../theorems/arithmetic/README.md) and [method](../METHODOLOGY.md). |
| `scope-upstream-contribution`, `qualify-upstream-contribution`, `manage-upstream-contribution`, `skill-tester` | Compare the merged Milne declaration with its follow-up, check scope, drift and provider evidence, and use the current contribution packages as the change base. | [Contribution assessment and fixtures](contribution-framework/README.md). |
| `link-management` | Check reader links, anchors and line ranges after restructuring. Keep public URL checks and visual rendering separate. | [Readiness](../READINESS.md). |
