# Mertens · Cancel the lower odd half

For every natural number $n$, the summatory Möbius function satisfies

$$
M(n)=\sum_{1\le k\le n}\mu(k)=
\sum_{\substack{n/2 < k\le n\\ k\text{ odd}}}\mu(k).
$$

The locked Lean sum includes zero with $\mu(0)=0$. Group its positive terms into odd indices and indices $2j$. If $j$ is even, the factor $4$ forces $\mu(2j)=0$. If $j$ is odd, coprimality with 2 gives $\mu(2j)=-\mu(j)$. Doubling pairs off precisely the odd indices at most $\lfloor n/2\rfloor$, leaving the stated interval. At $n=0$ both sums are empty after dropping the zero term. [Locked specification](../../evidence/sources/specifications/mertens/Spec.lean)

For $n=10$, the pairs $(1,2)$, $(3,6)$ and $(5,10)$ cancel, while 4 and 8 contribute zero. Only 7 and 9 remain, giving $M(10)=-1$. The same idea extends to any prime when the summand satisfies the corresponding pairing and vanishing laws. [Worked generalisation](../../theorems/number-theory/PRIME-WINDOW.md)

## Two formal routes

| Obligation | Lean declaration |
| --- | --- |
| Doubling even and odd arguments | [`moebius_two_mul_of_even` and `moebius_two_mul_of_odd`](../../evidence/theorem-sources/families/mertens/odd-half-succ/Submission.lean#L62-L74) |
| Advance the stride-two window by one input | [`oddTail_succ`](../../evidence/theorem-sources/families/mertens/odd-half-succ/Submission.lean#L169-L177) |
| Transport the recurrence, then connect the executable loop | [`oddTail_eq_mertens` and `impl_correct`](../../evidence/theorem-sources/families/mertens/odd-half-succ/Submission.lean#L190-L206) |
| Identify the difference of two odd prefix sums | [`sum_moebius_eq_oddPart`](../../evidence/theorem-sources/families/mertens/odd-half-filter/Submission.lean#L126) |
| Shortcut individual terms while retaining the full index range | [`muTerm_eq` and `go_eq`](../../evidence/theorem-sources/families/mertens/per-value-2adic/Submission.lean#L64-L92) |

The successor proof splits by parity of the new upper endpoint and its halved index. A window-boundary term is either inserted, removed, or unchanged. The filter variant uses an independent proof of odd-prefix subtraction. The full-range variant retains the original range and replaces factoring at multiples of four and certain even terms. It also changes accumulation. [Historical statement, source and checker evidence](../../evidence/verification/families/mertens.json)

## Measured scope

The successor-window candidate reduced the sum of local Callgrind instruction references by **60.28%** against the archived factor-list baseline on inputs 25, 50, 80, 150, 300 and 500. The filter and successor forms had nearly equal aggregate instruction counts at the observed repeat resolution. The full-range variant combines two changes, so its aggregate result cannot identify a unique mechanism. These are historical local replays on the recorded inputs. [Matched observations](../../evidence/measurements/recovered/mertens-fourway.json)
