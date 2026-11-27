# Adverse results and limitations

All headline observations are historical. The controlled publication benchmark has no samples. Lean 4.36 and 4.37 transfer, full-plan performance and official scores remain open for this slice.

## Adverse and inconclusive results

| Change tested | Retained observation | What it rules out |
| --- | --- | --- |
| Partition `rw [hmm]` → `simp only [hmm]` | Wall contrast changed from −30.640 ms in A/B/B/A to +20.677 ms in B/A/A/B. | An order-independent elaboration gain in those observations |
| Fibonacci shared odd doubling | Local replay rose from 60,576,433 to 61,873,402 `Ir`. Matched wall observations were also slower. | A gain for that sharing change on the tested workload |
| Packed SHA-256 state | The one-step proof-free probe added 30,866,356.5 mean `Ir` (+19.05%). | A replay gain for that packed representation at the selected target |
| Prime-count guarded wheel mask | At `n = 1000`, the guarded mask added 107,079 mean replay `Ir` (+2.93%) and 560 export bytes. | An instruction reduction at that input |
| Permanent pruning and scheduling | A sparse case slowed to 1.377843× its baseline despite pruning. The cached-minimum variant's native ratio on eight official-like inputs was 1.026918784. | A general rule that reducing scans lowers native runtime |

The [selected historical claim records](../evidence/measurements/adverse-observations.json) preserve the source references and scope. The two Permanent wrong-helper controls also show why small certificates need their own acceptance evidence. [Permanent controls](../findings/permanent.md#verification)

## How to read the numbers

- **Certificate bytes** describe the serialised named-root closure. Receipt records and enriched graph nodes have separate counting rules. The observed reductions supply no measured checker time, memory or runtime effect.
- **Prime-count wall and CPU** cover complete Lean compiler processes with `--profile` and warm specification dependencies. The four-A/two-B ordinary repeat has material baseline wall variation. The separate trace runs use additional instrumentation.
- **SHA-256 instruction references** come from Callgrind on a single four-step target. The accompanying wall and RSS readings are instrumented observations. Official instruction counts, native runtime effects and full-plan scaling remain unmeasured here.
- **Proof checking and finite controls** answer different questions. The printed universal statements and transitive axiom sets are tied to the recorded sources. Finite answer controls cover their listed inputs. The prime-count timing runs establish strict compilation of the exact pair. Their receipt has no separate native fresh-checker or axiom readback.

The older Permanent C3/C5 multi-root export sizes refer to a different export boundary. This release uses the retained named-root L5/L6 files. The L5 report's written byte difference disagrees with its endpoints, which yield exactly 2,344,139 bytes. The follow-up export receipt agrees with those endpoints. [Permanent evidence](../evidence/verification/permanent.json)
