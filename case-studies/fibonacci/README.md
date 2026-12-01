# Fibonacci · Transport an adjacent pair through doubling

The verified recursive state is $(F(n),F(n+1))$ at every $n\le\text{fuel}$. If the recursive call yields $(a,b)=(F(m),F(m+1))$, the identities

$$
F(2m)=a(2b-a),\qquad F(2m+1)=a^2+b^2
$$

produce the pair for $2m$. For $2m+1$, the second component is the sum of these two values. The induction calls on $\lfloor n/2\rfloor$ and proves the reduced input fits the remaining fuel. At zero the pair is $(0,1)$. The final projection recovers the locked `Nat.fib` value. The even identity uses the natural subtraction $2b-a$, which stays nonnegative for the adjacent Fibonacci pair. [Identities and pair proof](../../evidence/theorem-sources/families/fibonacci/fd/Submission.lean#L30-L79) · [Locked specification](../../evidence/sources/specifications/fib/Spec.lean)

A different ordinary identity uses Cassini to replace the even-stage cross product with two squares and an explicit parity correction. The retained formal pair invariant applies to the standard doubling expressions, with no Lean proof or benchmark transfer for the Cassini alternative established here. [Cassini arithmetic](../../theorems/number-theory/README.md#two-squares-from-cassini)

The shared-odd-doubling proof form retains the universal pair invariant. In the local replay comparison its instruction count increased from 60,576,433 to 61,873,402 and the matched wall samples were slower. The observation measures one expression-sharing pattern in the retained environment. [Proof records](../../evidence/verification/families/fibonacci.json) · [Adverse observations](../../evidence/measurements/adverse-observations.json)
