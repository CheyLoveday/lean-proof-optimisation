# Partitions · From multiplicity sums to a row recurrence

Lean verifies that the packed evaluator returns the locked partition count for every natural number, including zero. The proof shows how to choose a radix that keeps every intermediate coefficient separate throughout the computation. [Lean theorem](../../evidence/theorem-sources/families/partition/packed-row/PackedPartition.lean#L254-L261) · [Hosted odProof receipt](../../verification/manifests/packed-partition-4.35.0.json)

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

For a target total $n$, encode a row of $n+1$ counts as digits of one natural number $E$ in base $B$. On adding part $d=k+1$, start at stride $s=d$. Each step replaces $E$ by $(E+B^sE)\bmod B^{n+1}$ and doubles $s$. These shifts add the choices of taking another $s/d$ copies of the part. The modulo operation discards degrees above $n$.

For example, at $n=4$ the row for part 1 is $[1,1,1,1,1]$. Allowing part 2 gives two shifts, by 2 and 4. With base 4 the packed word changes from 341 to 677 to 933. Reading the final digits from low to high gives $[1,1,2,2,3]$. Its last entry counts the three partitions of 4 using ones and twos.

The invariant says that each updated coefficient plus a nonnegative shifted remainder of the completed row equals that row's coefficient. Each intermediate coefficient is therefore at most the completed one. At every retained index $i\le n$, Lean proves $\operatorname{partAux}(k,i)\le(n+1)^k$. For $k\le n$, the chosen radix $2^{(n+1)n+1}$ is strictly larger. This is enough to prove carry-free shift-add, full row transport, and correctness after extracting the $n$th coefficient. The verified controls cover $n=0$ and a radix-two example where the coefficient 2 carries out of its digit. [Shift-add theorem](../../evidence/theorem-sources/families/partition/packed-row/PackedPartition.lean#L89-L92) · [Row transport and controls](../../evidence/theorem-sources/families/partition/packed-row/PackedPartition.lean#L183-L266) · [Ordinary coefficient theorem](../../theorems/combinatorics/README.md#partition-coefficients-without-carry)

The proof-only odProof run on Modal used Lean 4.35.0. All six checker stages passed on the same export, with seven named roots and coverage over 160 project declarations. The aggregate export axiom audit records `propext` and `Quot.sound`. [Hosted receipt](../../verification/manifests/packed-partition-4.35.0.json) · [Frozen source and proof packet](../../evidence/verification/partition/packed-partition-research.zip) · [Replay plan](../../verification/replay-plans/packed-partition.json)

The earlier experimental rewrite `rw [hmm]` to `simp only [hmm]` preserves the scan statement and its public consumer. Reversing measurement order reversed the sign of the historical wall contrast. Both compiled proof forms are retained, and the observations leave the speed effect unresolved. [Proof records](../../evidence/verification/families/partition.json) · [Adverse and inconclusive observations](../../evidence/measurements/adverse-observations.json)
