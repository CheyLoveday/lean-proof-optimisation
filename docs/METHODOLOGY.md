# Dependency-aware proof optimisation

A theorem can carry a sizeable transitive proof dependency into a certificate. The Permanent case tests whether replacing one such theorem with a locally proved equivalent changes the correctness closure while preserving the implementation export. [Permanent case study](../findings/permanent.md)

## Structural model

Let $G=(V,E)$ be a directed declaration graph with an edge from each declaration to each dependency. Write $C_G(r)$ for the declarations reachable from root $r$, including $r$. For a reachable declaration $g\ne r$, define

$$
D_r(g)=C_G(r)\setminus C_{G-g}(r).
$$

Among the originally reachable vertices, deleting $g$ makes exactly those vertices unreachable whose every path from $r$ passes through $g$. A path that avoids $g$ survives in $G-g$, which proves both directions of the equivalence. Thus $D_r(g)$ is the set dominated by $g$, including $g$ itself. The **strict dominated subtree** excludes $g$.

For fixed nonnegative additive declaration weights $w(v)$, a structural ranking is

$$
S_r(g)=\sum_{v\in D_r(g)} w(v).
$$

Unit weights rank by node count. Serialised export bytes have their own accounting because declarations share encoded data. If $i$ is the implementation root, the protected set is $I=C_G(i)$. The portion of $D_r(g)$ outside $I$ is the structural opportunity under this protection. A proof-only change must preserve the implementation, including any dependency that $i$ still reaches.

For the actual replacement, compare baseline and intervention closures $C_A$ and $C_B$. Report removed names $C_A\setminus C_B$, introduced names $C_B\setminus C_A$, shared names $C_A\cap C_B$ and the net count change. Inspect declaration content or use byte identity where unchanged content matters. A shared name can have a different value or type.

## Worked example in Permanent

Take $r$ as `Submission.impl_correct`, $i$ as `Submission.impl` and $g$ as `Nat.testBit_two_pow`. Traversing each baseline graph with the gateway deleted reproduces 720 strict dominated nodes. The gateway is outside both retained implementation closures. The actual replacement removes 675 named nodes in each comparison and introduces 18 in L5 and 17 in L6, for net reductions of 657 and 658. [Selected graph and export record](../evidence/verification/permanent.json)

The old **receipt census** counts `def`, `thm`, `axiom` and `opaque` records. Its L5 counts are 1,675 and 1,059. Its L6 counts are 1,684 and 1,067. The **enriched graph** follows constants, literal support, projection and inductive or mutual links, with distinct constructor and recursor nodes. Reachable-name and receipt differences answer different questions. This worked example uses the hashes of the retained exports and the richer graph report. An older one-node implementation count is excluded from the calculation.

The workflow proceeds from extracting the exact roots to attributing dependencies, ranking gateways and substituting a proved equivalent. Verify the statement and protected implementation before measuring each resource at its own boundary. Dominance is established graph theory. The experiment applies it to theorem substitution and tests the resulting export directly.

## Reproduce the evidence checks

1. Run `shasum -a 256 -c evidence/SHA256SUMS`, or `sha256sum -c evidence/SHA256SUMS` on GNU systems. The checksum file covers the [selected artefacts](../evidence/manifest.json) and their manifest. Git identifies the explanatory text and figure.
2. For Permanent and SHA-256, count the bytes of the linked NDJSON files with `wc -c`. The Permanent record includes the receipt census, the separate graph counts and the historical implementation-export identity evidence. Each pair publishes one canonical copy of its implementation export.
3. Recompute the prime-count medians from the six ordinary calls in the [compile record](../evidence/measurements/primecount-v7.json). Recompute SHA-256 medians from the two A and two B rows in the [replay record](../evidence/measurements/sha256-replay.json). For a reduction, divide the baseline minus the intervention by the baseline. For closure growth, reverse the subtraction.
4. To regenerate the figure from the retained SHA-256 data, run `python3 figures/render_sha256.py` with Python and Matplotlib 3.10.9. The [figure source](../figures/render_sha256.py) records the data digest in the generated SVG. Both axes start at zero and use their own units.

The experiments used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The included specifications and judge configuration come from evaluator revision `940f0a2ead23ef70ab1387edabb347e629111edd`. The exact source and available tool hashes are listed in the case records. These offline checks establish evidence integrity and arithmetic. The receipt outcomes describe the earlier runs.
