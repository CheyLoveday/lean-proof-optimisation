# Claims and evidence

The five findings concern frozen source pairs and named measurement boundaries. This register uses the [artefact manifest](../evidence/manifest.json) to bind each observation to its original record.

| Claim | Supported conclusion | Primary evidence |
| --- | --- | --- |
| C1 · Equivalent theorem substitution | Replacing one library dependency compressed the correctness export in two Permanent variants. The historical A/B identity receipts report equal implementation-export bytes and digests within each variant. | [Permanent source and controls](../findings/permanent.md), [export and verification record](../evidence/verification/permanent.json) |
| C2 · Arithmetic dependency elimination | The two named correctness exports each lose all 240 `Int` and all 131 `Lean.Omega` receipt records. | [Receipt convention and counts](../findings/permanent.md#what-the-exports-show), [dependency analysis](METHODOLOGY.md#worked-example-in-permanent) |
| C3 · Explicit proof construction | A fixed disjunction witness reduced the observed median whole-file elaboration wall time and tactic time for the matched prime-count source pair. The historical ordinary repeat contains four A calls and two B calls. | [Proof and all observations](../findings/primecount.md), [source-bound compile record](../evidence/measurements/primecount-v7.json) |
| C4 · Computational restructuring | Direct traversal of the round constants and schedule reduced Callgrind `Ir` on the selected SHA-256 input. | [Equivalence and target](../findings/sha256.md), [A/B/B/A replay record](../evidence/measurements/sha256-replay.json) |
| C5 · Separate resource objectives | On that SHA-256 pair, fewer local replay instruction references accompanied a larger full correctness export. A smaller export is therefore an unreliable universal proxy for lower replay cost. | [Matched byte and replay measurements](../findings/sha256.md#what-the-replay-shows) |

The [limitations](LIMITATIONS.md) cover coverage, measurement and adverse outcomes. The native checker and axiom evidence is reported at its recorded scope. It supports proof acceptance where recorded.
