# Lean Proof Optimisation

**Experimental research into computational efficiency, proof construction and dependency-aware optimisation in Lean&nbsp;4.**

*Active research · Initial findings*

This research programme investigates how mathematical representation, proof construction and transitive declaration dependencies affect the resources needed for formally verified computation.

## Initial findings

| Finding | Historical observation | Measurement scope |
| --- | --- | --- |
| [Theorem substitution](findings/permanent.md) | **39.53%** (L5) and **39.17%** (L6) smaller correctness exports. Paired implementation exports were reported byte-identical. | Permanent named-root export bytes |
| [Arithmetic dependencies](findings/permanent.md#what-the-exports-show) | **240 `Int` and 131 `Lean.Omega` records removed** from each correctness export. | Declaration receipt census |
| [Explicit proof constructors](findings/primecount.md) | **44.26%** lower median wall time and **65.71%** lower median tactic time. | Prime-count whole-file Lean profile |
| [Direct list traversal](findings/sha256.md) | **7.97%** fewer local replay instructions for `roundsK`. | Callgrind instruction references on one four-step SHA-256 target |
| [Closure trade-off](findings/sha256.md#what-the-replay-shows) | The same SHA-256 change added **139,717 bytes (10.65%)** to the correctness export. | Full correctness export bytes |

![Baseline and roundsK in two panels. Median local Callgrind replay falls from 674.877 to 621.102 million instruction references. The full correctness export grows from 1.312 to 1.452 MB.](figures/sha256-trade-off.svg)

The source corpus contains **83 comparison records across eight problem families**, **74 benchmark-eligible pairs** subject to fresh qualification, and **124 registered artefacts**. These are inventory counts. This first snapshot selects three case studies with inspectable sources and receipts.

## Start here

| Research domain | Case study | Question |
| --- | --- | --- |
| Proof-dependency optimisation | [Permanent L5 and L6](findings/permanent.md) | Which declarations can an equivalent local lemma remove from a correctness export? |
| Proof-construction optimisation | [Prime counting](findings/primecount.md) | Can the known position in a disjunction replace repeated tactic search? |
| Computational optimisation | [SHA-256](findings/sha256.md) | What changes when the round loop consumes the constants and message schedule directly? |

The [dependency method](docs/METHODOLOGY.md) explains how to rank candidate dependencies and compare realised changes. The [claim register](docs/CLAIMS.md) links each finding to its evidence and scope. The [adverse results and limitations](docs/LIMITATIONS.md) include order sensitivity and cases where plausible optimisations increased the measured cost.

## Inspect and verify

Each case links to the exact Lean source, its frozen specification and the relevant export, observation or verification record. Run the checksum command from the repository root.

```sh
shasum -a 256 -c evidence/SHA256SUMS
```

The [artefact manifest](evidence/manifest.json) records the origin, revision, hash and licence basis of each file. The [reproduction notes](docs/METHODOLOGY.md#reproduce-the-evidence-checks) explain the measurement boundaries and figure derivation. The current results are historical local evidence. Fresh controlled benchmarks, Lean version transfer and official evaluation remain unrun for this release.

## Related research

- The [Lean Kernel Challenge](https://github.com/SAIRcompetition/lean-kernel-challenge) provided the initial evaluation setting. [ODSkills](https://github.com/CheyLoveday/odskills-public) provides reusable workflows for proof and evidence review.
- Related Lean proof engineering includes [RelativeSerre restriction](https://github.com/leanprover-community/riemann-hypothesis/pull/942), [crystalline Galois reduction](https://github.com/leanprover-community/riemann-hypothesis/pull/962), [RH Type I research](https://github.com/CheyLoveday/RH-public) and the [DZQ integral local trace proof](https://github.com/Deicyde/diophantine-z-q/pull/160).
- The [ExactCIs formal verification record](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/formal-verification.md) documents a selected six-checker result from the related proof assurance work. odProof is a separate project.

[Attribution and licences](NOTICE.md)
