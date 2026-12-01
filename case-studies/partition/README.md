# Partitions · From multiplicity sums to a row recurrence

Let $q_k(n)$ count partitions of $n$ with parts at most $k$. Split a partition into the cases of using no part $k+1$ and using at least one. In the second case, deleting one copy gives a unique partition counted by $q_{k+1}(n-(k+1))$. This gives the guarded recurrence

$$
q_{k+1}(n)=q_k(n)+
\begin{cases}
q_{k+1}(n-k-1), & k+1\le n,\\
0, & n<k+1.
\end{cases}
$$

The base row is $q_0(0)=1$ and $q_0(n)=0$ for $n>0$. The guard keeps the combinatorial step equivalent to the source specification, whose subtraction is on natural numbers. [Locked multiplicity recurrence](../../evidence/sources/specifications/partition/Spec.lean) · [Guarded recurrence](../../evidence/theorem-sources/families/partition/dp/Submission.lean#L34)

The scan carries a reversed prefix of the new row and a forward suffix of the previous row. At position $m$, the reversed prefix entry $k$ is the coefficient already computed for position $m-(k+1)$ when $k+1\le m$. Induction gives the full DP row, and its diagonal entry recovers the locked result. [Scan invariant](../../evidence/theorem-sources/families/partition/dp/Submission.lean#L71) · [Full row and final extraction](../../evidence/theorem-sources/families/partition/dp/Submission.lean#L130-L155)

## Packed coefficients and proof-form control

Binary multiplicities give a finite shift-add refinement of the truncated generating function if the radix exceeds every transient coefficient. The ordinary proof supplies a conservative radix from a multiplicity-tuple bound. Formal transport through the packed implementation remains open in the recovered corpus. [Packed coefficient theorem](../../theorems/combinatorics/README.md#partition-coefficients-without-carry)

The experimental rewrite `rw [hmm]` to `simp only [hmm]` preserves the scan statement and its public consumer. Reversing measurement order reversed the sign of the historical wall contrast. Both compiled proof forms are retained, and the observations leave the speed effect unresolved. [Proof records](../../evidence/verification/families/partition.json) · [Adverse and inconclusive observations](../../evidence/measurements/adverse-observations.json)
