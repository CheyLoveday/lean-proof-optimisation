# The Rule 110 pulse on rings of width divisible by four

On the repeating `1110` background, flip the cell at site zero from one to zero. For every ring width $N=4m$ with $m\ge3$, this pulse enters a cycle after exactly two updates and returns to its cycle entry after exactly $6m$ more. Width 4 has preperiod 1 and period 2. Width 8 starts on a cycle of period 16.

The useful proof move is to find a pattern that acts as a spatial marker and another that distinguishes the phases of the motion. The three-step displacement then supplies the return time, and the two pattern tests establish its minimality.

## Setup

Take sites in $\mathbb Z/N\mathbb Z$ with site zero at the left of the written word. Let $F$ update each site from its left neighbour, itself and its right neighbour. The local rule $f$ has outputs `01110110` on neighbourhoods ordered from `000` to `111`. Write $\tau_s x(i)=x(i-s)$ for translation right by $s$. Then $F\tau_s=\tau_sF$, by applying the same local rule in translated coordinates.

Let $B(i)=1$ exactly when $i\not\equiv3\pmod4$. This defines a cyclic row because $4\mid N$. Evaluating the four site residues gives $FB=\tau_2B$, so at time $t$ the background is $B_t=\tau_{2t}B$. Define $X_0$ by flipping $B$ at site zero and $X_t=F^tX_0$. The preperiod is the first time $a$ for which $X_{a+p}=X_a$ for some $p>0$. The least such $p$ at time $a$ is the period.

## A local calculation that works for every width at least 12

Write $D_t$ for the sites where $X_t$ differs from $B_t$. The following table uses integer sites read modulo $N$. The entries in the last two columns give starting sites of cyclic words, including words that cross site zero.

| Time $t$ | Background zero residue mod 4 | $D_t$ | Starts of `00` | Starts of `000` |
| ---: | ---: | --- | --- | --- |
| 0 | 3 | $\{0\}$ | $\{-1\}$ | $\varnothing$ |
| 1 | 1 | $\{-1,1\}$ | $\varnothing$ | $\varnothing$ |
| 2 | 3 | $\{-1,1,2\}$ | $\{1,2\}$ | $\{1\}$ |
| 3 | 1 | $\{-2,-1,2\}$ | $\{-3,-2,1\}$ | $\{-3\}$ |
| 4 | 3 | $\{-3,-2,-1,1,3\}$ | $\{-3\}$ | $\varnothing$ |
| 5 | 1 | $\{1,3,4\}$ | $\{3,4\}$ | $\{3\}$ |

To verify the defect columns, start from $D_0=\{0\}$. Away from the radius-one expansion of $D_t$, the three input bits all equal the background, so the output equals $B_{t+1}$. With $a=\min D_t$ and $b=\max D_t$, evaluate the outputs on $[a-1,b+1]$. At each site $i$ in that interval the inputs are $B_t(j)\oplus [j\in D_t]$ for $j=i-1,i,i+1$. At time two the changes at sites minus one and one turn the neighbourhood of output site zero from `011` into `110`. Both triples produce one. At output site minus one the inputs change from `101` to `111`, which changes the output from one to zero. The following strings give the full local output calculation in increasing site order.

| Transition | Output interval | Output on the background | Output on the pulse row |
| --- | --- | --- | --- |
| $0\to1$ | $[-1,1]$ | `110` | `011` |
| $1\to2$ | $[-2,2]$ | `10111` | `11100` |
| $2\to3$ | $[-2,3]$ | `111011` | `001001` |
| $3\to4$ | $[-3,3]$ | `1101110` | `0011011` |
| $4\to5$ | $[-4,4]$ | `101110111` | `101111100` |

Here is why the calculation is uniform in $N$. Across the five transitions $b-a\le6$. Every input used in the check lies in $[a-2,b+2]$, so for each $j$ in that window and $d\in D_t$, $|j-d|\le b-a+2\le8<N$. Hence $j\equiv d\pmod N$ if and only if $j=d$. The output interval also injects into the ring. The periodic background letters in the table therefore give the actual cyclic neighbourhoods, even near the cut. The same reasoning checks word starts on $[a-\ell+1,b]$ for $\ell=2,3$ using inputs on $[a-\ell+1,b+\ell-1]$. A word outside those starts sees the background alone, whose zeros are isolated.

## Exact preperiod and period

At time five the background and all defect sites are those at time two translated right by two. Thus $F^3W=\tau_2W$ for $W=X_2$. Translations commute with the rule, so for every $q\ge0$ and $0\le r<3$,

$$
F^{3q+r}W=\tau_{2q}F^rW.
$$

1. **Separate the temporal phases.** The numbers of cyclic `00` starts in $W,FW,F^2W$ are 2, 3 and 1. Translating a row preserves this count. A return to $W$ therefore requires $r=0$.
2. **Measure the order of the displacement.** The only `000` start of $W$ is at site one. The only such start of $\tau_{2q}W$ is at site $1+2q$. The two rows can be equal only if $N\mid 2q$, and that condition also makes the translation the identity. Since $N=4m$, the smallest positive such $q$ is $2m$. The least period of $W$ is $3(2m)=6m$.
3. **Exclude the prefix.** Every row from time two onwards is in one of the three translated phases and hence has at least one cyclic `00` start. The row at time one has none. It cannot be on that cycle. If the row at time zero were recurrent, its image at time one would also be recurrent by determinism, contradicting the exclusion. This proves exact preperiod two.

## Rows with spatial symmetry

On an indexed ring of positive width $N$, let $d$ be the least positive shift in cells that fixes a row $W$. Suppose $F$ commutes with rotations, $F^kW=\tau_sW$ for $k>0$ and an integer shift $s$, and each phase $F^rW$ with $0<r<k$ is distinguishable from $W$ up to rotation. Then the least positive return time of $W$ is

$$
\frac{k d}{\gcd(d,|s|)}.
$$

**Proof.** A shift by $N$ fixes $W$, so $d$ exists. The shifts fixing $W$ are exactly the multiples of $d$. Indeed, for any such shift $a$, divide $a$ by $d$ with remainder $0\le b<d$. Undoing the whole shifts by $d$ shows that $b$ also fixes $W$. Minimality of $d$ gives $b=0$.

Write a return time as $kq+r$ with $0\le r<k$. Commutation and displacement give $F^{kq+r}W=\tau_{qs}F^rW$. The phase hypothesis forces $r=0$. The row returns after $q$ blocks precisely when $d\mid qs$. Put $g=\gcd(d,|s|)$. Since $d/g$ and $s/g$ are coprime, this is equivalent to $d/g\mid q$. The first positive block count is $d/g$, also when $s=0$. The checked Lean lemma uses the least return under the spatial shift as a premise. This arithmetic deduction identifies that premise for a cyclic word. The separate Rule 110 proof verifies it at $d=4m$, $k=3$, $s=2$ and excludes both transient rows. [Generic Lean inference](second-pass/DisplacementPeriod.lean#L53-L68) · [Rule 110 instantiation](all-widths/Rule110AllWidths.lean#L167-L175)

**Worked rotation.** Rotate a twelve-cell word two places per tick. The single mark in `100000000000` has spatial period twelve and first returns in six ticks. The three equally spaced marks in `100010001000` have spatial period four and return in two. In code, find the first positive occurrence of the word inside two concatenated copies. Its offset is $d$, since a width-$N$ window at offset $a$ reads the cyclic word starting at $a$. One substring search and a greatest common divisor give the first spatial return. Run `python3 theorems/rule110/rotation_example.py` from the repository root for the two examples and finite checks against direct rotation. [Executable example](rotation_example.py)

The phase hypothesis has content even for rotations. With one mark on three cells take $F=\tau_1$. Two ticks certainly give a shift of two. Counting only two-tick blocks gives a return at six ticks, while the actual first return is three. The intermediate phase is a rotation of the starting row.

## The two small rings

At width 4 the exact orbit from the seed is `0110 → 1110 → 1011 → 1110`. At width 8 the following are the rows at times 0 through 16, in order. Each of the first 16 rows is distinct.

```text
01101110 11111010 10001111 10011000 10111001 11101011 00111110 01100010
11100110 10101111 11111000 10001001 10011011 10111110 11100011 00100110
01101110
```

The generic defect table first fails at time five on the width-eight ring. At time four the site $-3$ in $D_4$ coincides with site five. The update at site four reads sites three, four and five. In the generic calculation those inputs are `111`, giving zero. The alias at site five makes them `110`, giving one. The actual time-five row has defects only at sites one and three.

## Prior work and verification

Martínez, McIntosh, Seck Tuoh Mora and Chapa Vergara give the two-site, three-generation displacement of Rule 110's A glider and identify the cyclic word `1110` in the same displacement diagram. Their construction starts from cycles in the de Bruijn diagram and phase expressions. The calculation here starts from a fixed one-site flip of that cyclic background and tracks its preperiod and least period over every positive width divisible by four. The shared displacement and background give a direct comparison. Priority for the exact seed-and-width classification is unassessed. [Rule 110 phases, §4.3 and Figure 7](https://arxiv.org/html/0706.3348v1#S4.SS3)

This page gives the ordinary proof. The width-256 special case has an existing Lean declaration. The finite controls independently enumerate the trajectory of the pinned seed on every fourth width from 4 through 80 and on widths 124 and 256, and detect adverse rule and period mutations. [Existing width-256 Lean proof](../../evidence/theorem-sources/rule110/global-dynamics/Rule110CyclePeriod.lean) · [Control source](../../evidence/verification/second-pass/rule110-ring-widths.py) · [Control results](../../evidence/verification/second-pass/rule110-ring-widths.json)

The new Lean package contains the reusable displacement inference `Workbench.ReturnTime.leastReturn_of_displacement` and a separate package for the exact cycles at widths 4 and 8. The generic inference asks for a commuting translation step, the displacement equality, exclusion of the other temporal phases and the least spatial return. The small-ring proofs use the frozen specification's `stepRow` directly. The declaration `iterate_stepRow_eq_iterRow` connects the proof's iterate to the same specification's `iterRow`. These declarations passed all six checkers and the strict axiom audit on Lean 4.35.0. The replay plan identifies the frozen inputs and requested checks. [Generic inference](second-pass/DisplacementPeriod.lean) · [Small-ring source](second-pass/Rule110SmallRings.lean) · [Replay plan](../../verification/replay-plans/rule110-second-pass.json) · [Observed verification](../../verification/manifests/rule110-second-pass-4.35.0.json)

The width-parametric Lean declaration `Workbench.Rule110AllWidths.exact_cycle` proves the exact cycle for every natural `m ≥ 3`. Its seed has length `4 * m`, is zero at site zero, and otherwise reads the background `1110` in indexed order. The proof connects the locked list step to a periodic integer row and recovers the whole row from its indexed cells. [Exact theorem](all-widths/Rule110AllWidths.lean) · [Cyclic list bridge](all-widths/Rule110Cyclic.lean)

The formal local calculation chooses a representative in $[-5,N-6]$ for the left, centre and right reads and for each cell of a marker. It proves absence of modular aliasing on these windows and checks the five local updates. Phase exclusion uses the isolated `00` at time three and the absence of `000` at time four. The unique `000` at time two proves the least spatial return. Time one has no `00`, and every translated recurrent phase contains one, excluding both times zero and one as cycle entries. The named theorem passed on Lean 4.35.0 with odProof's six checkers and strict axiom audit. [Local table and markers](all-widths/Rule110PulsePhases.lean) · [Hosted verification](../../verification/manifests/rule110-all-widths-4.35.0.json)
