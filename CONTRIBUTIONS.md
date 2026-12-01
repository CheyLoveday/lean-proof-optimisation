# Lean contributions and verification practice

## Riemann Hypothesis

Two merged contributions changed proof construction while retaining the mathematical interface. The figures below are medians of within-pair changes on the PRs' paired Linux compiler workloads. The [portable observation record](evidence/verification/contributions/upstream-observations.json) keeps the target and direct importer samples, toolchain, held patches and merge identities.

| Contribution | Mathematical mechanism | Target effect | Direct importer |
| --- | --- | --- | --- |
| RelativeSerre, three post-#644 pairs | Apply the existing restriction isomorphism with local unfolding for type matching. The recorded elaborated definition body matches. | 49,718,597,690 fewer user-mode instructions (4.388%) and 6.00 s less wall time | `FinitenessStep` wall −0.11 s and peak RSS +1,380 KiB |
| Crystalline first Chern class, six pairs | Build the nine-field good-reduction action using `homGal_good_of_galRed`, with the same reduction witness and explicit coefficient map. | 48,156,310,470 fewer user-mode instructions (4.917%) and 4.095 s less wall time | `SumCoord` wall +0.42 s, although the target-to-importer sequence finished 3.624 s sooner at the paired median |

The `restrictAbIso` change concerns how a term with fixed isomorphism and arguments is elaborated. The crystalline change replaces nine assembled fields with an existing theorem in `Mo.rhoSys_ex.act`. The separate `Mo.lev_good.red` change was held fixed in both arms in the latter comparison. The scopes stop at the respective direct importers. These historical measurements leave time to `Main` open. [RelativeSerre PR #942](https://github.com/leanprover-community/riemann-hypothesis/pull/942) · [Crystalline PR #962](https://github.com/leanprover-community/riemann-hypothesis/pull/962)

## Diophantine Z in Q

PR #249 gives a proof of `MilneFiniteDegreeBoundPrint` for elliptic and cyclotomic finite 2-primary Tate coefficients. TauCeti's local cohomological-dimension bound gives vanishing in the appropriate higher degrees. The continuous-cochain bridge transfers vanishing to DZQ's complex, producing a primitive in degree `k + 2` for every cocycle in degree `k + 3`. This discharges an input used inside the restricted-converse lane. The open-board count remained unchanged.

The one-file contribution passed a historical focused native build and transitive axiom audit on Lean 4.35.0. The maintainer also confirmed the hosted build before the merge. The observed axioms were `propext`, `Classical.choice` and `Quot.sound`. [Merged theorem PR #249](https://github.com/Deicyde/diophantine-z-q/pull/249) · [Merge and hosted check confirmation](https://github.com/Deicyde/diophantine-z-q/pull/249#issuecomment-7230619733) · [Portable record](evidence/verification/contributions/upstream-observations.json)

### DZQ integration follow-up

The maintainer's subsequent instruction scoped an existing-file PR that uses the new theorem downstream and keeps the `hH` parameter in `Resolution.lean` to avoid an import cycle. Two call sites, `bookDuality` and `calibrationShape_of_literature`, supply `milneFiniteDegreeBoundPrint_proof` in place of a projection. `CalibrationBookProps` has eight fields after removing the now-proved premise. The other five changed files update docstrings. The special hosted discharge check is out of scope for existing-file wiring. [Maintainer request](https://github.com/Deicyde/diophantine-z-q/pull/249#issuecomment-7230295530)

| State | What the evidence supports |
| --- | --- |
| Frozen contributor qualification | Base `1292c391c`, head `dcdeba93c`. The recovered candidate and retained receipt bind 19 passed selections, one incomplete and two blocked. Both the baseline and candidate aborted in the same byte-identical `CommonCoordinate7Frobenius` file. The contributor's `CalPointActual` build, `actual_pointHalf` audit and complete baseline comparison remain blocked. |
| Maintainer-review eligibility | The scoped invitation admitted the integration work for maintainer review. The submission disclosed the incomplete contributor-side checks. The review head `3e306f789` on `d415070d4` retains the exact outgoing patch and seven Lean file hashes. Those static facts do not rerun a changed import closure. |
| Publication authorisation | The actual submitted and merged PR is public evidence of what was disclosed for that contribution. Permission to take up the integration and a public record for that PR are separate from authority to publish this research snapshot. |
| Maintainer integration | A maintainer-owned build on `d706d536c` completed successfully. Its seven affected files match the contributor's candidate after removing comments. It includes the 24 importing modules, `CalPointActual`, `OneProof.Main` and `OneProof.Discharges`, with the previously blocked declaration included in the maintainer's reported audit. |
| Landed revision | PR #267 merged as `58a6fe6e`. The seven landed blobs match the submitted blobs exactly. The review also confirmed the merge is an ancestor of the observed upstream `main`. |

The common allocator failure remains an infrastructure blocker for the frozen contributor comparison. The successful maintainer run has its own revision, trust boundary and scope. The portable record gives the exact revisions, affected file hashes, policy sources and outstanding contributor checks. [Integration PR #267](https://github.com/Deicyde/diophantine-z-q/pull/267) · [Maintainer build report](https://github.com/Deicyde/diophantine-z-q/pull/267#issuecomment-7258925836) · [Hosted run](https://github.com/Deicyde/diophantine-z-q/actions/runs/46276928112) · [Integration evidence](evidence/verification/contributions/dzq-integration.json)

## Verification infrastructure and skills

odProof runs source-bound Lean verification with separate statement, axiom, checker and comparison boundaries. The six-checker reference is a distinct proof assurance project, with an actual published evidence record in ExactCIs. The Workbench [manifests](verification/manifests/README.md) identify which checks apply to this snapshot. [ExactCIs verification](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/formal-verification.md)

ODSkills supplies reusable procedures for mathematical correspondence, bounded evidence, kernel profiling and development review. The [contribution framework assessment](methodology/contribution-framework/README.md) extends the existing scoping, qualification and lifecycle packages on their review branch and includes regression cases for early maintainer review, stricter admission and revision drift. [ODSkills](https://github.com/CheyLoveday/odskills-public)
