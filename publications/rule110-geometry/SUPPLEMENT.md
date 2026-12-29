# Mathematical and computational supplement

[Paper landing page](README.md) · [Standalone paper PDF](manuscript.pdf)

## Dynamics and reconstruction

| Paper result | Exact scope | Proof and checks |
| --- | --- | --- |
| Local Boolean calculus | All eight input triples and all 64 pairs of baseline and defect triples. XOR is addition in $\mathbb F_2$. | [ANF and nonlinear damage law](../../evidence/theorem-sources/rule110/first-principles/Rule110LocalCalculus.lean#L15) |
| Sharp asymmetric causal interval | Infinite lattice in indexed left-to-right orientation, at every natural depth $t$. The input radii are $\lceil 2t/3\rceil,t$. On periodic lifts the upper window suffices. Aliasing can change minimality. | [Three-step forgetting and composition](../../evidence/theorem-sources/rule110/first-principles/Rule110CausalCones.lean#L34), [endpoint lower bounds](../../evidence/theorem-sources/rule110/global-dynamics/Rule110ConeSharpness.lean#L30) and [periodic lift for positive width](../../theorems/rule110/all-widths/Rule110Cyclic.lean#L96) and [width-256 specialisation](../../evidence/theorem-sources/rule110/first-principles/Rule110SpecCausal.lean) |
| Defect memory | A one-site change survives one and two updates on an arbitrary infinite background. The explicit width-256 witness first coalesces at time three. Two adjacent changes can disappear after one. | [512-context local theorem](../../evidence/theorem-sources/rule110/first-principles/Rule110DamageMemory.lean#L24), [global two-update theorem](../../evidence/theorem-sources/rule110/first-principles/Rule110DamageMemory.lean#L42) and [collision witnesses](../../evidence/theorem-sources/rule110/first-principles/Rule110DamageMemory.lean#L83), [finite replay](results.json) |
| Exact coherent orbit | Site-zero flip of repeating `1110`. Width $4m$ with $m\ge3$ has transient length two and least period $6m$. Widths four and eight have pairs $(1,2)$ and $(0,16)$. | [Defect and marker tables, proof and exceptions](../../theorems/rule110/RING-WIDTHS.md), [all-width Lean root](../../theorems/rule110/all-widths/Rule110AllWidths.lean#L153) and [hosted receipt](../../verification/manifests/rule110-all-widths-4.35.0.json) |
| Joint time-space phase | For $N=4m$ with $m\ge3$, each of the three phases starting at time two has $N$ distinct translates, giving $3N$ states. $F$ adds two and right translation adds three in the coordinate $q\bmod 3N$. | Ordinary corollary below, with complete state and operation checks at width 256 in [replay](replay.py) |
| Forbidden family and cyclic multiplicity | `010^k10` for positive $k$ cannot be emitted by an open path. Wrapped-window statements use their explicit bounds. A positive-width indexed ring has one natural-valued trace term per predecessor. Width zero has one empty predecessor and trace four. | [Forbidden-word source](../../evidence/theorem-sources/rule110/global-dynamics/Rule110ForbiddenWord.lean), [closed pair paths](../../evidence/theorem-sources/rule110/global-dynamics/Rule110CyclicPredecessor.lean#L218), [trace-to-fibre bridge](../../evidence/theorem-sources/rule110/global-dynamics/Rule110TraceFibre.lean#L779) |

Let $N=4m$ with $m\ge3$. The update and translation commute, $F\tau_s=\tau_sF$. For exact phase reconstruction, the time-two and time-three rows each have one `000` start, and the time-four row has one `00` start. Thus all three phases have spatial period $N$. The counts of cyclic `00` starts are respectively $2,3,1$, so different temporal phases cannot be translates. The coordinate $q=2r+3s\pmod{3N}$ identifies the row $\tau_sF^r X_2$ because $r$ is recovered modulo three and then $s$ modulo $N$. At $r=2$, advancing time adds two to $s$ and returns $r$ to zero. This also adds two to $q$. The phase calculation uses the published width-parametric defect and marker results. The joint phase coordinate draws on unpublished SPRoUT spacetime research. No uniform one-cell observation horizon is asserted here.

Use the [Rule 110 theorem reader](../../theorems/rule110/README.md) and [claim-to-Lean crosswalk](../../verification/CLAIM-CROSSWALK.md#rule-110) for the other declarations and receipts. The phase corollary and the statistical constructions below use ordinary proofs and finite replay. Their Lean dependencies stop at the public cycle and predecessor results described above. The checked fibre identity uses natural-valued row weights. The partition function over real weights follows by ordinary multiplication and summation over the finite paths.

## One-step statistics

In the pair basis `00, 01, 10, 11`, with sources as rows and destinations as columns, the matrices are

$$
T_0=\begin{pmatrix}1&0&0&0\\0&0&0&0\\1&0&0&0\\0&0&0&1\end{pmatrix},\qquad
T_1=\begin{pmatrix}0&1&0&0\\0&0&1&1\\0&1&0&0\\0&0&1&0\end{pmatrix}.
$$

- **Exact support.** Start with the identity relation on pair states. Each label appends its Boolean relation. At depth $N$, sum word counts at relations having at least one diagonal entry. The replay cross-checks this all-relations count with backward automata and inclusion–exclusion over the four possible seam states. This counts indexed words, including every distinct rotation as its own word.
- **Multiplicity and local compatibility.** The natural trace is checked against every target up to width 10 by literal ring enumeration. At width eight, 154 outputs have a cyclic predecessor, 206 avoid `01010`, and 186 pass open-boundary tests at every cut. `00000001` belongs to the latter set and has no cyclic predecessor. The [fibre histograms](results.json) include empty fibres.
- **Activity.** The 768 rows are sampled uniformly over both temporal orbits and all translations of the three seed phases. Translating the sampled phase index preserves the marginal in each tile corner. An active corner has bit one. There are 571 active states per marginal and two jointly active tiles. The replay compares whole-row and packed updates, checks both phase generators at every state, and verifies the four-letter `0110` characterization and the cyclic seam count. The results include the 768-bit signal in phase order and the indexed width-256 rows at times zero through five.
- **Mismatch weights.** For $u=e^{-\beta}$ and $\beta\ge0$, split paths by local agreement with each target site. The trace of the product of $T_{y_i}+uT_{1-y_i}$ yields one factor $u$ per mismatch. The coefficient of $u^k$ counts the $k$-mismatch inputs. For $0\le u\le1$, terms at positive energy total at most $(2^N-\nu(y))u$. The replay counts the full polynomial by direct enumeration for the all-zero and false-survivor width-eight targets. It tests $u=0,1/3,1,2$ exactly, applying the bound only within its domain.
- **Replica count.** The factor for each site is $T_0\otimes T_0+T_1\otimes T_1$. Expand the product to sum over words used by both replicas. This gives the ordered count including pairs of identical inputs. The replay compares the 16-state transfer with a separate walk recurrence over overlapping pairs of paired input symbols, and with direct squared fibre counts up to width 10. Normalising by $2^{2N}$ gives the collision probability of the one-step pushforward of independent uniform inputs. The negative base-two logarithm of the collision probability gives the order-two Rényi entropy $H_2=-\log_2\Pr(Fx=Fx')$. Exact integers are stored; the reported logarithm and support fraction are rounded.

## Arithmetic and historical controls

[Reusable arithmetic theorems](../../theorems/arithmetic/README.md) cover iteration transport, high-phase modular conjugacy, product windows, bounded carries, cyclic decoding and the all-one end-around-fold boundary. [The affine extraction obstruction](../../theorems/arithmetic/README.md#affine-extraction-and-the-reachable-image) distinguishes the ordinary degree bound from the compiled conditional `FourthParityLaw` consequence for reachable image windows. That consequence uses specific finite image cubes; the general affine-arithmetic law has a separate Lean bridge obligation.

The [Rule 110 case study](../../case-studies/rule110/README.md), [experiment registry](../../evidence/experiment-registry.jsonl) and [candidate census](../../evidence/measurements/recovered/candidate-lineage-coverage.json) preserve the batched initializer, dense and duplicated transition, sparse gathering, constant-motive recursion, literal refinements and adverse alternatives. The [historical paired comparisons](../../evidence/measurements/recovered/r110-linux-pairs.json) use a different harness from the final moving-frame panel. The [practice receipts](../../evidence/measurements/recovered/r110-practice.json) have separate candidate-identification limits and measurement boundaries.

The historical seed-width `wide97` probe used 8,005,761 and 7,992,753 Darwin task instructions over two cycles. Each cycle includes two measurements at each of six inputs per arm. Candidate 052 used 7,667,192 and 7,653,397 in the corresponding totals. These are measurements of the prepared targets. A different `wide97` preparation stopped before measurement. [Measured probe](../../evidence/measurements/recovered/r110-052-search-seed.json) · [Failed preparation](../../evidence/measurements/recovered/r110-052-search-rejected-wide97.json)

## Halo Four and the locked specification

At a retained lane $j$ in an input of length $n$, the self-update digit identity uses $102\le j<n$. The exit digit identity uses $103\le j<n$. The two earlier input digits for the stencil are 51 and 102 lanes back. The normalised block takes windows of lengths $614,512,410,256$ from a 768-lane replication, with offsets $k=102,102,102,154$. The phase increments $5k-255$ sum to 1280, which is zero modulo 256. In each stage, a shifted mask preserves the selected bits while allowing multiplication and addition to work at the accumulated shift. The executable puts the total right shift of 2,308 bits at the exit. [Window and phase construction](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6872) · [Delayed-mask identity](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6896)

| Step in the correctness argument | Lean source |
| --- | --- |
| Read seed and depth, form the initial 256-cell row and define the target encoding | [Locked `Spec.lean`](../../evidence/theorem-sources/rule110/Spec.lean), [`CyclicWindow.initialize_encoded`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L5896) and [`CyclicWindow.correct`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L5984) |
| One-step encoding transport; recover the ordinary packed row | [`CyclicWindow.transform_encoded`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L5748), [`CyclicWindow.decode_encoded`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L5812) |
| Independent two- and one-step remainders | [`CyclicMoving.pairEncoded`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6234), [`CyclicMoving.trimEncoded`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6326) |
| Replicate the cyclic window and control the guarded carries | [`Halo.replicate_encoded`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6859), [`Halo.self_carry`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6530), [`Halo.exit_carry`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6551) |
| Prove the normalised block and move the shifts into the later masks and exit | [`Halo.normalizedBlock_encoded`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6879), [`Halo.delayed_four`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6932), [`Halo.block_encoded`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6958) |
| Compose the blocks and the remainders for every natural input | [`GenericBlockFour.iter_blocks`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6980), [`GenericBlockFour.impl_correct`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L6994) |
| Transport the block theorem to the literal block and its reference wrapper | [`HaloLiteral.block_correct`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L7080), [`HaloReference.impl_correct`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L7106) |
| Identify the final literal implementation and universal root | [`Submission.eq_reference`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L7119), [`Submission.impl_correct`](../../evidence/sources/rule110-experiments/halo4/Submission.lean#L7122) |

The [verification record](VERIFICATION.md) binds the source, specification and toolchain to the public checker evidence. The `--fresh` run checks the imports and declarations in a fresh Lean environment with the bundled Lean kernel. It is a replay separate from compilation and uses the same kernel implementation. The all-width pulse theorem's six-checker receipt concerns a different package and Lean version.

## Matched performance and competition evidence

The published [singleton record](../../evidence/measurements/recovered/r110-halo4-local.json) has all six inputs, two repeats and three arms, including the identical Halo copy. The moving-frame control is identified by SHA-256 `cdcf407f07e1a027521faca8c0b41916e4e9da4a805f2d0f9b0cd27c6ca11a2a`. Its source is not in this edition. The comparisons use that control throughout. The older `046`, `052` and `054` sources are different candidates. The results can be recalculated from archived records. A complete source-level reproduction of the matched benchmark requires the exact moving control and historical harness. Local wall observations came from a contended host. Peak RSS was not recorded for this comparison.

Practice run 1393 shows medians and a candidate attribution. Its receipt lacks an uploaded digest. The official leaderboard separately identifies the 549,153-byte source by the same SHA-256 as the [frozen Halo Four submission](VERIFICATION.md#implementation-identity). Select the extended leaderboard and expand Overdog.ai to see the case medians and source digest. [Official Rule 110 results](https://competition.sair.foundation/competitions/lean-kernel-challenge/leaderboard?problem=ca-rule110)

| Official board | Placement | Per-case medians summed | Instructions |
| --- | ---: | ---: | ---: |
| Real-time | 19th of 66 | 6 | 3,563,006 |
| Extended | 3rd of 60 | 16 | 47,059,672 |

The medians of the ten additional cases total 43,496,666. The organisers sum one median per input, using three attempts for each input. [Competition scoring method](https://competition.sair.foundation/competitions/lean-kernel-challenge/report)

## Reproduction

Run from the root of Lean Proof Optimisation with Python 3.10 or later and assertions enabled. Check both manifests. The replay verifies the SHA-256 of the historical singleton JSON before reading its records and checks each matched pair. The exact counts use Python integers and rational mismatch weights.

```sh
shasum -a 256 -c evidence/SHA256SUMS
(cd publications/rule110-geometry && shasum -a 256 -c SHA256SUMS)
python3 publications/rule110-geometry/replay.py > /tmp/rule110-geometry-results.json
cmp /tmp/rule110-geometry-results.json publications/rule110-geometry/results.json
```

With Python 3.10 or later, Matplotlib, librsvg's `rsvg-convert` and Tectonic, rebuild the PDF from `manuscript.tex`. The build stages two existing SVGs and regenerates the phase and benchmark plots in a disposable directory. Tectonic uses a cached or downloadable TeX resource bundle. Build to a scratch path to compare with the retained PDF.

```sh
sh publications/rule110-geometry/build-pdf.sh /tmp/rule110-geometry-rebuilt.pdf
cmp /tmp/rule110-geometry-rebuilt.pdf publications/rule110-geometry/manuscript.pdf
```

For the implementation proof, use `lean` and its bundled `leanchecker` from Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Check `lean --version` before building. Run the following in a fresh scratch directory with exact copies of the files linked above. Preserve both originals in the repository. No benchmark or competition evaluation follows from this command.

```sh
export LEAN_PATH=.
lean -DautoImplicit=false -DwarningAsError=true -o Spec.olean Spec.lean
lean -DautoImplicit=false -DwarningAsError=true -o Submission.olean Submission.lean
leanchecker --fresh Submission
printf 'import Submission\n#check Submission.impl_correct\n#print axioms Submission.impl_correct\n' > Audit.lean
lean -DautoImplicit=false -DwarningAsError=true Audit.lean
```

## Version and attribution

Revision 2, based on the public edition at `432e0e4b95fcdbb692f7a778da637a9d0d2cedba`. [SHA-256 manifest](SHA256SUMS) · [Source and redistribution verification](VERIFICATION.md) · [Repository attribution and licences](../../NOTICE.md)

The cone and predecessor figures and the historical measurement data are reused from their published paths. Figures 2 and 5 are generated for this article. The locked specification is from the SAIR Foundation Lean Kernel Challenge under the included Apache licence. Credits for the original Workbench proofs, evidence and consolidation appear in the repository notice. Unpublished SPRoUT research supplied the observational-phase framing and finite comparisons. The exact counts included here are regenerated by the standalone code in this directory.
