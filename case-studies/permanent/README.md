# Permanent · Support, pruning and carry-free subset states

At each recursion step, a row contributes only through unused columns with nonzero entries. Replacing the full row scan by a list of its nonzero indexed entries preserves the sum for every dimension, row list and used-column mask. The proof inducts on rows and compares summands for zero entries, used columns and available nonzero columns. [Uniform support theorem](../../evidence/theorem-sources/families/permanent/l3/Submission.lean#L51) · [Locked specification](../../evidence/sources/specifications/permanent/Spec.lean)

## Two ways to reduce the search

1. **Remove entire zero branches.** If a remaining row has no unused support, no injective completion of the remaining rows can contribute. The list-based suffix check and its cached bitmask form discharge this same condition. For a support mask $S$ and used mask $U$, the guard tests $S\mathbin{\&}U=S$. Proofs for both values of the scanning phase justify alternating checks. The skipped phase still performs the ordinary recursion, and a triggered guard replaces a branch already proved zero. [Suffix obstruction and pruning](../../evidence/theorem-sources/families/permanent/l4/Submission.lean#L58) · [Mask test](../../evidence/sources/permanent/l5-a/Submission.lean#L43) · [Alternating proof](../../evidence/sources/permanent/l6-a/Submission.lean#L246)
2. **Change the state representation.** For width $w$, a subset-table entry indexed by $u<2^w$ gives the value of the recursion at used mask $u$. Reversed row processing starts from the empty suffix and makes table lookup at mask zero the final extraction. Packing all entries into one natural number requires preserving the digit bound across every transition. [Plain table invariant](../../evidence/theorem-sources/families/permanent/l1/Submission.lean#L55) · [Packed row step](../../evidence/theorem-sources/families/permanent/l7/Submission.lean#L426)

### Bound and transport

Suppose there are at most $w$ remaining rows with nonnegative integer entries bounded by one. Each of the at most $w$ choices for a row contributes no more than the previous bound. After $t$ rows, each coefficient is at most $w^t$ and the chosen radix $2^{w^2+1}$ strictly exceeds it. The empty-row case and width zero are included. The exact packed-row equality, the coefficient bound and initialisation together give the iteration invariant. The final digit has the locked permanent value. [Coefficient bound](../../evidence/theorem-sources/families/permanent/l7/Submission.lean#L574) · [Packed iteration and extraction](../../evidence/theorem-sources/families/permanent/l7/Submission.lean#L646-L679)

## Computation, proof dependencies and resources

- The uniform support DFS reduced the summed local wall measure by **71.73%** and maximum retained per-case replay RSS by **70.87%** in separate full local runs against the locked DFS baseline. One R3 aggregate favoured the dimension-16-only source over uniform support. [Full-run evidence](../../evidence/measurements/recovered/permanent-threeway.json)
- The $2^n$ bit identity has the same statement under the local proof used by L5 and L6. Substitution cut correctness-export bytes by **39.53%** and **39.17%** respectively, while historical paired records report byte-identical implementation exports. [Detailed proof-dependency case](../../findings/permanent.md)
## Packed table and fallback

The same recurrence can use packing throughout the evaluation or choose its representation by dimension. The fully packed implementation (L7) keeps all subset coefficients in one natural number through every row. The fallback (L8) uses that approach at widths up to six and switches to the alternating bitmask pruning implementation at larger widths. Each proves `∀ n, Submission.impl n = permanentSpecN n`. The retained Lean 4.33.1 records show successful strict compilation and native fresh checking for both modules. [Fully packed Lean source](../../evidence/theorem-sources/families/permanent/l7/Submission.lean#L721-L735) · [Fallback Lean source](../../evidence/theorem-sources/families/permanent/l8/Submission.lean#L998-L1023) · [Proof receipts and axioms](../../evidence/verification/families/permanent.json)

| Local evaluator outcome | Fully packed | Fallback |
| --- | --- | --- |
| Completed cases | 10 of 15 | 15 of 15 |
| Width six | 5 of 5 | 5 of 5 |
| Width twelve | 5 of 5 | 5 of 5 |
| Width sixteen | First build failed and four cases were unrun | 5 of 5 |
| Sum of replay wall times across all 15 cases | Unavailable | 17.469962456 s |
| Largest replay RSS across all 15 cases | Unavailable | 1,553,728 KiB |
| Full correctness export | 9,339,900 bytes | 9,820,260 bytes |

The width-six cases use packing in both implementations. At width twelve the packed run took 6.375 to 6.486 seconds per case. The fallback run took 0.239 to 0.467 seconds on the same inputs. Each value comes from one target-declaration replay in a separate local evaluator run. The source change includes the representation switch and its proof, so these observations do not isolate the cost of one operation. The first width-sixteen input was `71077100717`. Build preparation produced no diagnostic and the cause remains unresolved. The evidence supplies neither a complete timing comparison at that width nor a measured optimum for the dispatch threshold. [All fifteen inputs, raw-record digests and measurement boundary](../../evidence/measurements/recovered/permanent-packed-fallback.json)

<details>
<summary>Every evaluator slot and its retained measurements</summary>

| Width | Input | Packed wall (ns) | Packed peak RSS (KiB) | Fallback wall (ns) | Fallback peak RSS (KiB) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 28064292647 | 24,419,064 | 83,740 | 25,088,967 | 83,648 |
| 6 | 26230790088 | 24,614,176 | 83,788 | 25,407,621 | 83,888 |
| 6 | 26754739663 | 24,418,213 | 83,552 | 24,966,663 | 83,468 |
| 6 | 28361232070 | 24,479,960 | 83,888 | 24,611,560 | 83,804 |
| 6 | 29556043951 | 24,780,371 | 83,616 | 24,577,094 | 83,600 |
| 12 | 53794586207 | 6,411,698,503 | 4,931,776 | 238,990,799 | 169,588 |
| 12 | 54079857374 | 6,453,399,944 | 4,925,612 | 466,509,636 | 246,916 |
| 12 | 54224806958 | 6,375,122,929 | 4,931,884 | 463,701,722 | 246,864 |
| 12 | 51875434732 | 6,450,480,619 | 4,935,108 | 411,926,256 | 230,524 |
| 12 | 54751654040 | 6,485,633,370 | 4,933,236 | 272,277,967 | 181,356 |
| 16 | 71077100717 | BUILD-ERROR | Unavailable | 2,194,257,818 | 736,620 |
| 16 | 72835838140 | not-run | Unavailable | 4,388,291,111 | 1,312,076 |
| 16 | 72703668916 | not-run | Unavailable | 2,176,160,093 | 730,468 |
| 16 | 70268834944 | not-run | Unavailable | 5,508,453,727 | 1,553,728 |
| 16 | 69508517010 | not-run | Unavailable | 1,224,741,422 | 460,252 |

</details>
