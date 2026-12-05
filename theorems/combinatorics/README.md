# Combinatorics · Exact recurrences and their representations

The [Permanent](../../case-studies/permanent/README.md) proof ladder runs from the used-column recursion through support restriction and obstruction pruning to a carry-free subset-table representation. The [partition](../../case-studies/partition/README.md) ladder runs from a multiplicity sum through an ascending coefficient scan to the diagonal extraction. The following proposition explains which extra bound is required to compress the partition scan into one integer.

## Partition coefficients without carry

Let $0\le K\le N$ and let $q_K(m)$ count partitions of $m$ using parts at most $K$. Choose a power-of-two radix $B$ such that

$$
B > \prod_{k=1}^{K}\left(1+\lfloor N/k\rfloor\right).
$$

Starting at $E=1$, for each $1\le k\le K$ and each $r\ge0$ with $2^rk\le N$, apply

$$
E\leftarrow (E+B^{2^rk}E)\bmod B^{N+1}.
$$

Then digit $m$, for every $0\le m\le N$, is exactly $q_K(m)$.

1. **Represent each multiplicity.** In the product of the factors $1+z^{2^rk}$ for a fixed $k$, choices of powers encode the binary digits of the multiplicity $a_k$. Every $0\le a_k\le\lfloor N/k\rfloor$ has exactly one admissible expansion. All omitted factors contribute only above degree $N$.
2. **Bound every partial coefficient.** A monomial choice in any partial factor product injects into the list of multiplicities $(a_1,\ldots,a_K)$ by binary uniqueness. If the resulting monomial has degree at most $N$, each $a_k\le\lfloor N/k\rfloor$. Thus every low-degree coefficient is at most the product in the hypothesis, including coefficients of intermediate products.
3. **Transport.** At base $B$, multiplication by $B^{2^rk}$ shifts digits. The sum of the two words in each update gives the coefficient update without carry among retained digits by the uniform bound. Contributions of degree above $N$ disappear modulo $B^{N+1}$. Induct through the factors and read any digit. For $N=0$, the empty product and no updates leave $E=1$.

The number of shift-add updates is $\sum_{r\ge0}\min(K,\lfloor N/2^r\rfloor)$. For $N>0$ this is strictly less than $2N$ by comparison with the geometric series and the vanishing discrete tail. It counts operations on large integers. The [Lean DP](../../evidence/theorem-sources/families/partition/dp/Submission.lean) verifies the ordinary row recurrence.

Lean also verifies the packed factors, iteration and extraction for an implementation using radix $2^{(N+1)N+1}$. This choice follows from the bound $(N+1)^k$ for row $k$. The theorem `PackedPartition.rows_eq` gives all retained coefficients through row $N$, and `PackedPartition.eval_correct` recovers the locked partition count for every natural $N$. [Packed implementation and proof](../../case-studies/partition/README.md#packed-coefficients-and-proof-form-control) · [odProof receipt](../../verification/manifests/packed-partition-4.35.0.json)
