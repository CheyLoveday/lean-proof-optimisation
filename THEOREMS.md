# Mathematical theorems and verified transformations

The theorem registry identifies each statement, hypotheses, source, recorded proof and axiom status, and evidence where retained. `PUBLISHED` marks selection for this edition. Each row gives its own mathematical and formal status. Novelty is a separate question, and priority for the Rule 110 seed classification remains unassessed. The crosswalk supplies declaration-level navigation. [Theorem registry](evidence/theorem-registry.jsonl) · [Claim-to-Lean crosswalk](verification/CLAIM-CROSSWALK.md)

## Find a theorem by question

| Mathematical question | Result to start with |
| --- | --- |
| Which inputs can influence an output, and is the bound exact? | [Sharp causal cone](theorems/rule110/README.md#sharp-causal-cone) · [How a one-cell defect disappears](theorems/rule110/README.md#exact-difference-update-and-extinction) |
| When does a moving pattern return to its starting row? | [Rule 110 across ring widths](theorems/rule110/RING-WIDTHS.md) |
| How do overlapping local constraints count global solutions? | [Closed paths and weighted predecessor counts](theorems/rule110/README.md#labelled-paths-and-weighted-predecessor-counts) |
| When can terms be removed before summation or search? | [Prime-multiple cancellation](theorems/number-theory/PRIME-WINDOW.md) · [Permanent support pruning](case-studies/permanent/README.md#two-ways-to-reduce-the-search) · [Count by removing multiples](SELECTION.md#prime-counting-by-removing-multiples) |
| What information must a representation retain across iterations? | [Invariant transport and recovery](theorems/arithmetic/README.md#invariant-transport-and-lossless-readout) · [Adjacent Fibonacci pairs](case-studies/fibonacci/README.md) · [Polynomial cancellation](case-studies/polydisc/README.md) |
| When does one integer encode several coefficients exactly? | [Partition coefficients without carry](theorems/combinatorics/README.md#partition-coefficients-without-carry) · [Packed Permanent bounds](case-studies/permanent/README.md#bound-and-transport) |
| When is a proposed representation too restrictive? | [Affine extraction on the reachable image](theorems/arithmetic/README.md#affine-extraction-and-the-reachable-image) |

[Practise six of these moves on new problems](methodology/STRATEGIES.md) · [See how results were selected](SELECTION.md)

## Rule 110

| Result | Mathematical domain and distinction |
| --- | --- |
| Sharp asymmetric causal cone | Infinite rows at every depth, with periodic lifting of sufficiency to the locked width-256 specification |
| Exact damage identity and least possible single-flip extinction at step three | Local Boolean inputs, plus one- and two-step persistence on infinite rows and an explicit three-step collision on the 256-cell ring |
| Forbidden words and forward transport | Family `010^k10` for positive `k`. Wrapped finite-window statements retain their bounds. Equality on the one-step image gives exact evolution after the first ordinary step. |
| [Exact travelling-defect cycles](theorems/rule110/RING-WIDTHS.md) | Site-zero flip of repeating `1110`. Width `4m` for `m ≥ 3` has preperiod 2 and least period `6m`. The exceptional widths 4 and 8 have separate Lean declarations. |
| [Return on a row with spatial symmetry](theorems/rule110/RING-WIDTHS.md#rows-with-spatial-symmetry) | For a rotation-equivariant update, a $k$-step shift $s$ and exclusion of the other phases give least time $k d/\gcd(d,\lvert s\rvert)$ on a row of least spatial period $d$. Ordinary corollary of the generic Lean displacement theorem and the order of a cyclic shift. |
| Closed paths, exact trace and weighted pushforward | Positive-width rings for the trace identity. The fibre formulation also accounts for width zero. |
| Coupled state | Exact adjacent-pair update and lossless projection. Performance of alternate circuit models remains open. |

[Statements, arguments and diagrams](theorems/rule110/README.md) · [The Geometry of Causality](publications/rule110-geometry/README.md)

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
| [Partition](case-studies/partition/README.md) | Guarded recurrence and a carry-free packed evaluator proved correct for every natural input. [Lean theorem](evidence/theorem-sources/families/partition/packed-row/PackedPartition.lean#L257-L261) |
| [Fibonacci](case-studies/fibonacci/README.md) | Fast doubling and shared versus independent computation |
| [SHA-256](case-studies/sha256/README.md) | Arbitrary-list round equivalence and finite alternative representations |
| [Polynomial discriminant](case-studies/polydisc/README.md) | Exact cancellation, trimming and resultant identities |

[Number theory](theorems/number-theory/README.md) · [Combinatorics and exact algorithms](theorems/combinatorics/README.md) · [Selection and exclusions](SELECTION.md)
