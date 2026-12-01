# Six proof strategies to try on a new problem

Choose by the obstacle you face. Each worked result shows which fact makes the method valid. Try the exercise before opening its answer.

| If you need to… | Start with |
| --- | --- |
| Show that an influence bound cannot be tightened | [Prove the endpoint matters](#prove-the-endpoint-matters) |
| Count globally consistent solutions from local data | [Recover the global object from a closed path](#recover-the-global-object-from-a-closed-path) |
| Avoid terms or branches whose contributions vanish | [Cancel or prune before iterating](#cancel-or-prune-before-iterating) |
| Replace a growing history with a small state | [Carry the information needed by the next step](#carry-the-information-needed-by-the-next-step) |
| Compute several coefficients in one integer | [Bound intermediate coefficients before packing](#bound-intermediate-coefficients-before-packing) |
| Simplify a proof that already has the right statement | [Construct the witness and inspect its dependencies](#construct-the-witness-and-inspect-its-dependencies) |

## Prove the endpoint matters

**Recognise it.** A dependency estimate tells you how much input is sufficient. A lower bound requires two legal inputs that agree on the proposed smaller region but give different outputs.

**Worked move.** In three Rule 110 steps, the output at $i$ can ignore $i-3$ and still needs $i+3$. Compose the three-step dependency calculation to obtain upper bounds at every depth. A single occupied site against the zero row reaches the advancing left boundary, witnessing the right input endpoint. The opposite endpoint needs a different background. A flip in a period-four row gives a travelling defect whose phases supply a witness at each depth. The two witnesses explain why the two radii have different growth rates. The endpoint argument uses the infinite line, where two coordinates separated by the ring width remain distinct. [Causal-cone theorem and witnesses](../theorems/rule110/README.md#sharp-causal-cone)

**Try it.** On an infinite Boolean row let $(Gx)_i=x_{i-1}\lor x_i$. Find the smallest input interval for $(G^t x)_i$ and construct witnesses for both endpoints. Explain what can change on a ring of width one. [Worked answer](ANSWERS.md#one-sided-influence)

## Recover the global object from a closed path

**Recognise it.** Neighbouring constraints overlap, so the local witnesses must share data. Store the overlap as the state of a labelled graph.

**Worked move.** The Rule 110 triples $(a,b,c)$ give edges $(a,b)\to(b,c)$ labelled by the updated bit. On a ring, the last overlapping pair must agree with the first. Starting at the fixed cut, the shared coordinate reconstructs a unique row from a closed path. Matrix multiplication joins the labels and the trace enforces closure. Natural-number entries retain multiplicity. A Boolean matrix can answer existence, while the open-path count also includes assignments that fail at the cut. [Closed paths and trace](../theorems/rule110/README.md#labelled-paths-and-weighted-predecessor-counts)

**Try it.** On a positive-width binary ring with indexed sites, the desired edge label at $i$ is $y_i=x_i\oplus x_{i+1}$. For a prescribed row $y$, count the solutions for $x$. Explain where closure enters. [Worked answer](ANSWERS.md#cyclic-xor-labels)

## Cancel or prune before iterating

**Recognise it.** A sum has an injective pairing of opposite terms, or a branch forces one factor of every term to vanish.

**Worked move.** In Mertens at $n=10$, $(1,2)$, $(3,6)$ and $(5,10)$ cancel and the square-divisible terms vanish. For odd $k$, the Möbius weight at $2k$ is the negative of the weight at $k$. Pair them exactly when $2k\le n$. The partners are even, and doubling is injective, so the pairs are disjoint and both members lie in the sum. In Permanent, a suffix row whose entire nonzero support is already used makes every injective completion contribute zero. Passing the suffix test leaves the branch eligible. It can still fail because two rows need the same column. [Mertens pairing](../theorems/number-theory/PRIME-WINDOW.md) · [Permanent pruning](../case-studies/permanent/README.md#two-ways-to-reduce-the-search)

**Try it.** Let $p=3$ and give each positive $k$ indivisible by 3 weight $k$, its partner $3k$ weight $-k$, and each multiple of 9 weight zero. Evaluate the sum through 12 using the surviving index set. Which pair has its second member exactly at the endpoint? [Worked answer](ANSWERS.md#weighted-cancellation)

## Carry the information needed by the next step

**Recognise it.** A recurrence repeatedly transports a growing structure and the next observation depends on a fixed part of it.

**Worked move.** Fibonacci carries the adjacent pair $(F(m),F(m+1))$. Both doubling formulas can be evaluated from that pair, and adding the two doubled outputs supplies the missing successor in the odd case. An induction checks the new pair and the final projection returns the first component. A single Fibonacci value loses information needed by these formulas, as $F(1)=F(2)=1$ but their successors differ. SHA-256's exact schedule window uses the same proof order on a different state. Polynomial discriminant gives another transfer: prove equality for one cancellation step before transporting it through the consumer's recursion. [Fibonacci pair](../case-studies/fibonacci/README.md) · [SHA-256 window](../case-studies/sha256/README.md) · [Resultant recursion](../case-studies/polydisc/README.md)

**Try it.** A stream emits the integer sum of each consecutive triple, beginning when the third input arrives. Find a state independent of stream length, prove the update and readout invariant, and give two histories that would collide if it kept only the most recent value. [Worked answer](ANSWERS.md#streaming-triple-sums)

## Bound intermediate coefficients before packing

**Recognise it.** A recurrence combines nonnegative coefficients independently by position. Shifts and integer addition can simulate the step if the intermediate coefficients fit the radix.

**Worked move.** Encode $1+z$ as $1+B$. With $B=3$, its square has digits $1,2,1$ in ascending order, exactly the coefficients of the polynomial square. With $B=2$, the coefficient 2 carries and the integer 9 has ascending binary digits $1,0,0,1$. For partition coefficients the proof bounds every partial product, then truncates at the chosen degree. Permanent similarly proves a coefficient bound throughout the subset-table iteration. The bound needs to apply between updates as well as at final extraction. [Partition packed coefficients](../theorems/combinatorics/README.md#partition-coefficients-without-carry) · [Permanent radix bound](../case-studies/permanent/README.md#bound-and-transport)

**Try it.** Multiply $(1+2z)(1+z+z^2)$ by evaluating both factors at a radix $B$. Find the smallest integer $B\ge2$ that preserves all output coefficients as digits. Show the first carry at $B=3$. [Worked answer](ANSWERS.md#packing-a-polynomial-product)

## Construct the witness and inspect its dependencies

**Recognise it.** The proof already knows which branch holds, or an equivalent lemma can prove the same proposition with different dependencies.

**Worked move.** When $h_B$ proves $B$, a proof of $A\lor(B\lor C)$ can use `Or.inr (Or.inl hB)`. The two constructors follow the known path. In prime counting the residue similarly selects a branch of a fixed union. The retained timing compares that construction against tactic search for the same inclusion. Permanent addresses a different cost by exchanging one theorem proof. Trace dependencies from the exact correctness and implementation roots and inspect the realised closure, since a replacement can bring back a dependency that seemed removable. [Prime-count proof form](../findings/primecount.md) · [Permanent certificate dependencies](../findings/permanent.md)

**Try it.** Lean gives you `hC : C` and the goal `(A ∨ B) ∨ (C ∨ D)`. Write the constructors. In a separate certificate graph, the root depends on `g` and `h`, `g` depends on `a` and `s`, and `h` depends on `s`. Replace `g` with `g'` that depends only on `a`. Give the realised reachable-name changes and say what quantity to compare in the two serialised correctness exports to establish certificate shrinkage. [Worked answer](ANSWERS.md#lean-constructors-and-certificate-closure)
