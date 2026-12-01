# Mathematical and Lean engineering methods

A proof optimisation begins by identifying what the computation or the proof needs to preserve. Freeze the universal statement, the original representation, an exact candidate and a measurement boundary. Give each a separate identifier so that a result can survive a later change in proof form or measurement procedure.

| Method | Mathematical obligation | Engineering observation |
| --- | --- | --- |
| [Mathematical elimination](methodology/mathematical-transformation/README.md) | Equal result after cancelling or skipping work under precise hypotheses | Instruction, wall or memory effect measured for the selected workload |
| [Representation transformation](methodology/representation-optimisation/README.md) | Exact step bridge, initial membership, invariant closure and observation recovery | Conversion and loop cost, separately measured |
| [Proof transformation](methodology/kernel-profiling/README.md#proof-construction) | Same statement and relevant data definitions, acceptable transitive axioms | Elaboration, checker and importer observations at their own boundaries |
| [Dependency transformation](methodology/dependency-optimisation/README.md) | Proved equivalent substitution, preserved implementation and named roots | Realised closure and certificate bytes, independently of runtime |
| [Resource optimisation](methodology/kernel-profiling/README.md#matched-measurement) | Same eligible workload and semantics in each arm | A vector of observed resources, with unmeasured coordinates left unset |
| [Evidence qualification](REPRODUCIBILITY.md) | Mathematical interpretation, exact statement correspondence and recorded proof gates | Reproducible arithmetic and scoped claims supported by durable observations |

## Practise the strategies

Use the six worked strategies to choose a proof move, identify its load-bearing hypothesis and try it on a different problem. Each exercise has a separate answer. [Strategy guide](methodology/STRATEGIES.md)

## Transport and the recovered result

Let `X` be the source state space, `F` its step and `S ⊆ X` an invariant domain. Let `q : X → Y` encode into a working representation and let `G : Y → Y` be its step. Assume `q (F x) = G (q x)` for `x ∈ S` and `F x ∈ S` for `x ∈ S`. For any `x ∈ S` and natural `n`, induction gives `q (F^[n] x) = G^[n] (q x)`. The induction step applies the bridge to `F^[n] x`, which belongs to `S` by repeated closure.

A requested observable `h : X → Z` can be read from this representation when `h = h' ∘ q` on `S`. Full state recovery on `S` requires injectivity or extra information. If `q` is bijective onto an invariant target and the inverse is defined there, the bridge gives a conjugacy. These distinctions matter for Rule 110's reachable image, affine obstruction and coupled-state examples. [Arithmetic transport and obstruction](theorems/arithmetic/README.md) · [Global dynamics](theorems/rule110/README.md)

## From a theorem to a reusable experiment

**Mathematical identity → representation bridge → universal correctness → exact candidate → controlled measurement → transferable result.**

The first three steps establish a mathematical guarantee at the stated scope. A resource claim requires evidence from the final three. The SHA-256 example illustrates the difference: an induction proves identical round results for arbitrary lists while a four-step replay exhibits fewer instruction references and a larger certificate. [SHA-256 proof and measurements](findings/sha256.md)

Use the [claim and experiment template](methodology/EXPERIMENT-TEMPLATE.md) to preserve the chain and the [research record](methodology/RESEARCH-RECORD.md) to see how it was applied here.
