# Rule 110 dynamics and predecessor structure

Rule 110 has a sharp asymmetric input cone at every depth on the infinite lattice. An isolated initial flip survives one and two updates and can disappear completely after three. On a particular 256-cell periodic background, a different single flip first enters a cycle after two steps and has least period 384. The inverse dynamics admit a four-state labelled path model whose natural-number trace counts cyclic predecessors with their multiplicities.

## Start here

| Question | Result and evidence |
| --- | --- |
| Which initial cells can determine an output? | [Sharp causal cone](#sharp-causal-cone) |
| How long must one defect remain observable? | [Exact difference update and extinction](#exact-difference-update-and-extinction) |
| Which rows can appear after an update? | [Image invariants and forward transport](#image-invariants-and-forward-transport) |
| How does the travelling defect recur? | [Travelling defect on the 256-cell ring](#travelling-defect-on-the-256-cell-ring) |
| How many cyclic rows have a prescribed output? | [Labelled paths and weighted predecessor counts](#labelled-paths-and-weighted-predecessor-counts) |

Write $F$ for the simultaneous update and $f(l,c,r)=(c\lor r)\oplus(l\land c\land r)$ for its local rule. On the line, $(Fx)_i=f(x_{i-1},x_i,x_{i+1})$. On a ring of positive width the indices are cyclic; the 256-cell spec encodes site zero as the least significant bit. [Locked Lean specification](../../evidence/theorem-sources/rule110/Spec.lean)

## Sharp causal cone

For every natural $t$ and integer $i$, the interval $[i-\lceil 2t/3\rceil,i+t]$ is sufficient to determine $(F^t x)_i$ over all infinite rows. Either endpoint can affect the result. Reducing either radius while holding the other fixed loses information for some row. At $t=0$ both radii are zero and the smaller-radius statements are vacuous. The forward cone of an input flip at $j$ has the reverse orientation, $[j-t,j+\lceil 2t/3\rceil]$.

1. **Sufficiency.** The three-step single-site output admits a seven-input scalar map that ignores its extreme left input. One three-step block needs two sites to the left and three to the right. Compose these blocks and use the ordinary one- or two-step bound for the remainder.
2. **Right input endpoint.** A single initial one at $j$ reaches $j-t$ at time $t$, by induction on the advancing left boundary. Comparing with the zero trajectory exhibits the input at distance $t$ to the right of that output.
3. **Left input endpoint.** A flip at zero of the row with pattern $1110$ reaches a fixed defect shape after two steps. Every further block of three steps transports the shape two sites right. Its three phases, together with the cases $t=0,1$, supply a witness at the forward right endpoint for every $t$.

Periodic lifting transports the sufficiency statement to locked width-256 rows. On small rings, distinct input coordinates can coincide. The endpoint minimality theorem quantifies over infinite rows. [Sufficiency](../../evidence/theorem-sources/rule110/first-principles/Rule110CausalCones.lean) · [Sharpness theorem](../../evidence/theorem-sources/rule110/global-dynamics/Rule110ConeSharpness.lean) · [Lift](../../evidence/theorem-sources/rule110/first-principles/Rule110SpecCausal.lean)

![The directional input cone and two trajectories of the fixed extinction witness](../../figures/rendered/rule110-cone-extinction.svg)

## Exact difference update and extinction

Take a second trajectory whose input is the first with local XOR differences $d_l,d_c,d_r$. The output difference is exactly $L\oplus N$, with all products in $\mathbb F_2$.

$$
\begin{aligned}
L &=(cr)d_l \oplus ((1\oplus r)\lor l)d_c \oplus ((1\oplus c)\lor l)d_r,\\
N &=(1\oplus l)d_cd_r\oplus r d_l d_c\oplus c d_l d_r\oplus d_l d_c d_r .
\end{aligned}
$$

Expand the algebraic normal form $c\oplus r\oplus cr\oplus lcr$ at the shifted input and cancel the common terms. A neighbourhood containing only one changed site has zero nonlinear correction. Subsequent generations can contain several changed inputs to the same local update, where the quadratic and cubic terms matter. [Lean difference identity](../../evidence/theorem-sources/rule110/first-principles/Rule110LocalCalculus.lean)

The one-step persistence proof inspects two adjacent outputs, one of which must detect the flip. For two steps, the five possible output sites use a union of nine input sites. A complete 512-case Boolean proof establishes a detectable difference among those five outputs for any row on the line. The width-256 periodic lift also detects a single cyclic flip in these neighbourhoods because they contain distinct residues. The explicit 256-cell rows A = `0x2e8` and B = `0x3e8` differ only at site eight. The locked list dynamics sends both to `0x3b7` at time three.

| Time | A | B | Differing sites |
| ---: | --- | --- | --- |
| 0 | `0x2e8` | `0x3e8` | 8 |
| 1 | `0x3bc` | `0x23c` | 7, 8 |
| 2 | `0x2e6` | `0x326` | 6, 7, 8 |
| 3 | `0x3b7` | `0x3b7` | none |

The minimum refers to possible complete extinction of a single flip, with a universal lower bound and an explicit collision. Other flips can persist indefinitely. The library also includes the two-site collision `22,26 → 31` in one step. [Lean persistence and collision declarations](../../evidence/theorem-sources/rule110/first-principles/Rule110DamageMemory.lean) · [Finite diagram generator](../../figures/source/rule110_figures.py)

A separate finite classification treats the full depth-three dependency range. The ordinary radius-one estimate confines the affected outputs to sites $-3$ through $3$, which depend on the 13 input sites from $-6$ through $6$. Exhausting the $2^{13}$ contexts gives precisely the 16 windows matching `?10111?1000??`, with the flipped site at the centre. The first, central and final two bits are unrestricted. This is an exact finite certificate with a stated local reduction. The universal Lean roots cover the minimum and explicit witness; formalisation of the full classification remains open. [Control and exact contexts](../../evidence/verification/rule110/finite-controls-20261201.json)

## Image invariants and forward transport

Every positive-time row avoids `01010`. A complete local check of the seven entering bits supplies the five-output obstruction, which lifts to any site and to the locked 256-cell list dynamics. The four-state argument below strengthens this to the family `010^k10` for every $k\geq1$. The path statement covers open paths and the wrapped-window Lean statement carries its explicit length bound.

A map $G$ can replace the ordinary update after the first step if $G(y)=F(y)$ for each $y$ in $F(X)$. The first step enters $F(X)$; on that set $G(y)=F(y)\in F(X)$, so induction gives $G^t(F(x))=F^{t+1}(x)$. This is a correctness result for any such $G$. A concrete cheaper circuit and its measured effect remain open. [Image and tail theorems](../../evidence/theorem-sources/rule110/global-dynamics/Rule110ImageInvariant.lean) · [Forbidden windows in the locked dynamics](../../evidence/theorem-sources/rule110/global-dynamics/Rule110ForbiddenWord.lean)

## Travelling defect on the 256-cell ring

Let the reference phase be true at residues $0,1,2$ modulo four. Flip its site zero on the ring. At time two the changed sites relative to the reference are $255,1,2$. The 255 represents site $-1$ instead of dropping the negative-site defect. Translating the whole recurrent row two sites right equals three more applications of $F$.

1. Let $W$ be the time-two row and $\tau_2$ the right shift by two. A local computation plus periodic boundary checks gives $F^3W=\tau_2W$.
2. Equivariance under translation gives $F^{3q+r}W=\tau_{2q}F^rW$ for $r=0,1,2$. With $q=128,r=0$ this returns to $W$ because the ring width is 256.
3. The proof excludes each positive return shorter than 384 by comparing the three phases under the possible translations. It excludes a 384-step return starting at either of the two earlier times. Equality of lifted rows implies equality of the original length-256 lists.

This proves exact preperiod **2** and least period **384** for the specified pulse. The second-pass proof and Lean declarations extend this seed family to widths divisible by four, with different behaviour at widths 4 and 8. [Ring-width classification](RING-WIDTHS.md) The figure independently enumerates this exact orbit as a finite display. The Lean proof uses the transport argument and specific phase comparisons. [Transport](../../evidence/theorem-sources/rule110/global-dynamics/Rule110Cycle384.lean) · [Minimal period and official finite-ring bridge](../../evidence/theorem-sources/rule110/global-dynamics/Rule110CyclePeriod.lean)

![Exact site differences for the travelling pulse and its orbit on 256 sites](../../figures/rendered/rule110-travelling-orbit.svg)

## Labelled paths and weighted predecessor counts

A pair $(a,b)$ moves to $(b,c)$ on an edge labelled $f(a,b,c)$. A first label zero lands in $\{00,11\}$. The prefix `010` forces state `00`, each additional zero retains it, and the next one forces `01`, which has no zero-edge. This gives the universal `010^k10` obstruction for $k\geq1$. Avoiding `01010` alone is a necessary condition. The retained width-eight control finds 154 image rows and 206 rows avoiding this pattern. [Forbidden-word proof](../../evidence/theorem-sources/rule110/global-dynamics/Rule110ForbiddenWord.lean) · [Finite cost and image controls](../../evidence/theorem-sources/rule110/global-dynamics/cost_controls.py)

![Four overlapping binary-pair states and the eight Rule 110 labelled transitions](../../figures/rendered/rule110-predecessor.svg)

A periodic predecessor is equivalent to a **closed** path carrying the output labels in order. A row determines its adjacent pairs including the cut across the ring boundary. Conversely, the shared coordinate at each edge reconstructs one consistent row, and the labels enforce the locked output at every site. Start states refer to this fixed cut, so an output with rotational symmetry does not cause overcounting. [Closed-path equivalence](../../evidence/theorem-sources/rule110/global-dynamics/Rule110CyclicPredecessor.lean)

For a width-$n$ row $y$, multiply the $4\times4$ transfer matrices $T_{y_i}$ with entries over the natural numbers. The trace sums all closed paths with multiplicity. For $n>0$, the bijection gives

$$
\operatorname{tr}\!\left(\prod_{i=0}^{n-1}T_{y_i}\right)=\#\{x:F(x)=y\}.
$$

Summing by fibres, every weight $w:\{0,1\}^n\to\mathbb N$ satisfies

$$
\sum_x w(F(x)) = \sum_y w(y)\operatorname{tr}\!\left(\prod_{i=0}^{n-1}T_{y_i}\right).
$$

Width one has two preimages for zero. At width zero the empty matrix product has trace four and the unique empty row has one predecessor. The equality with trace and the weighted trace identity therefore require positive width. Fibre-based pushforward and total mass $2^n$ hold at width zero as well. [Natural trace, inverse maps and weighted pushforward](../../evidence/theorem-sources/rule110/global-dynamics/Rule110TraceFibre.lean)

The same adjacent-pair representation commutes with the forward update, and the second component gives a lossless readout. Its next second component evaluates exactly the original three-input rule. The pair-state result establishes correctness of this recoding. The bounded primitive comparisons found no gain for retaining the literal adjacent bits, and leave different circuit models open. [Coupled-state Lean source](../../evidence/theorem-sources/rule110/global-dynamics/Rule110CoupledState.lean) · [Cost controls](../../evidence/theorem-sources/rule110/global-dynamics/cost_controls.py)

## Evidence boundary

The historical Lean 4.33.1 receipts bind **15 first-principles** and **47 global-dynamics principal declarations** to exact module snapshots and transitive axiom lists. The first-principles roots used only `propext` and `Quot.sound`. The global-dynamics roots used subsets of `propext`, `Classical.choice` and `Quot.sound`. The frozen specification hash matches the original historical lock. Declaration-level exports and independent checker replays for these packages remain separate gates. The [finite macro replay](../../evidence/verification/rule110/global-dynamics/finite-audit-replay.json) records its coverage and provenance, including the finite computations beyond the universal Lean statements. [First-principles receipt](../../evidence/verification/rule110/first-principles/receipt.json) · [Global-dynamics receipt](../../evidence/verification/rule110/global-dynamics/receipt.json) · [Source origins](../../evidence/verification/rule110/source-origins.json) · [Reader and source audit](../../evidence/verification/rule110/reader-audit.md)

Regenerate the four Rule 110 figures with `python3 figures/source/rule110_figures.py`. The generator checks the locked truth table, the complete specified 256-cell cycle, the extinction example and the predecessor matrices. These checks concern the plotted domains. [Figure source](../../figures/source/rule110_figures.py)
