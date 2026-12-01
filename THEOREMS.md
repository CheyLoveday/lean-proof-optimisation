# Mathematical theorems and verified transformations

The [theorem registry](evidence/theorem-registry.jsonl) identifies each statement, hypotheses, source, recorded proof and axiom status, and public evidence where retained. The [claim-to-Lean crosswalk](verification/CLAIM-CROSSWALK.md) supplies declaration-level navigation. Formalisation status and novelty are independent. No general priority claim is made for known mathematical tools or for the Rule 110 results.

## Rule 110

| Result | Mathematical domain and distinction |
| --- | --- |
| Sharp asymmetric causal cone | Infinite rows at every depth, with periodic lifting of sufficiency to the locked width-256 specification |
| Exact damage identity and least possible single-flip extinction at step three | Local Boolean inputs, plus one- and two-step persistence on infinite rows and an explicit three-step collision on the 256-cell ring |
| Forbidden words and forward transport | Family `010^k10` for positive `k`. Wrapped finite-window statements retain their bounds. Equality on the one-step image gives exact evolution after the first ordinary step. |
| Travelling defect with preperiod 2 and least period 384 | One specified pulse and periodic background on 256 cells |
| Closed paths, exact trace and weighted pushforward | Positive-width rings for the trace identity. The fibre formulation also accounts for width zero. |
| Coupled state | Exact adjacent-pair update and lossless projection. Performance of alternate circuit models remains open. |

[Statements, arguments and diagrams](theorems/rule110/README.md)

## Arithmetic representations

The exact structures include invariant transport, phase conjugacy, shift and mask fusion, product-window carry correction, carry-free decoding, cyclic multiplication and end-around folding. The all-one boundary distinguishes end-around folding from reduction modulo the cycle modulus. Lossless decoding of a complete state implies injectivity on the admitted set.

The affine bit-two obstruction has two levels. The recovered Lean declaration proves a contradiction under `FourthParityLaw`. Formalising the general affine-arithmetic parity law and its bridge in Lean remains open. The ordinary mathematical argument and finite image controls are available. [Arithmetic statements and scope](theorems/arithmetic/README.md)

## Case studies

| Family | Mathematical throughline |
| --- | --- |
| [Rule 110](case-studies/rule110/README.md) | Causal structure, representation transport and bounded algorithm evolution |
| [Mertens](case-studies/mertens/README.md) | Odd-half cancellation and the parity of the half-index |
| [Permanent](case-studies/permanent/README.md) | Support filtering, injection-based pruning, packed subset iteration and finite carry bounds |
| [Prime counting](case-studies/primecount/README.md) | Wheel decomposition, constructive membership and bounded arithmetic alternatives |
| [Partition](case-studies/partition/README.md) | Recurrence equivalence, packed-state representation and proof-order controls |
| [Fibonacci](case-studies/fibonacci/README.md) | Fast doubling and shared versus independent computation |
| [SHA-256](case-studies/sha256/README.md) | Arbitrary-list round equivalence and finite alternative representations |
| [Polynomial discriminant](case-studies/polydisc/README.md) | Exact cancellation, trimming and resultant identities |

[Number theory](theorems/number-theory/README.md) · [Combinatorics and exact algorithms](theorems/combinatorics/README.md) · [Selection and exclusions](SELECTION.md)
