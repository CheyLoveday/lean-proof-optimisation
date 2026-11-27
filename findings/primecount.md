# Prime counting · Construct the disjunction

Replacing repeated `tauto` search with explicit constructors in `Submission.step_subset` reduced the observed median whole-file compilation wall time from **3.182 s to 1.774 s** and median tactic time from **2.215 s to 0.760 s**.

## What changed

The sieve groups strikes into a period of length 30. For a residue `r` with `7 ≤ r < 37` and no factor of 2, 3 or 5, `residues_aux` identifies one of `7, 11, 13, 17, 19, 23, 29, 31`. The goal is literal set inclusion for any `n` and period `q`.

```lean
theorem step_subset {n q r : Nat} (h7 : 7 ≤ r) (h37 : r < 37) (h2 : ¬ 2 ∣ r)
    (h3 : ¬ 3 ∣ r) (h5 : ¬ 5 ∣ r) : strikeSet n (30 * q + r) ⊆ blockSet n q := by
  have hr := residues_aux r (by simpa using h37) h7 h2 h3 h5
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp only [blockSet, Finset.subset_iff, mem_union]; tauto)
```

After reducing set inclusion to membership, a given strike belongs to a known component of the left-associated union. The first two branches of the new proof show how the position determines the term.

```lean
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inr hj
  · simp only [blockSet, Finset.subset_iff, mem_union]
    intro j hj
    exact Or.inl (Or.inr hj)
```

1. `residues_aux` enumerates the eight possible residues in the bounded window. The assumptions exclude every other value.
2. At `r = 31` the hypothesis `hj` is membership in the rightmost set, so `Or.inr hj` constructs the union witness. At `r = 29` one left step reaches a union whose right member has `hj`.
3. The remaining branches follow the same left-associated union, with seven left steps for `r = 7`. The quantified inclusion and executing sieve stay unchanged.

[Complete baseline](../evidence/sources/primecount/a/Submission.lean#L550-L555) · [Complete intervention](../evidence/sources/primecount/b/Submission.lean#L550-L578) · [Frozen specification](../evidence/sources/specifications/primecount/Spec.lean)

## What the repeat shows

| Median, ordinary profiled calls | Baseline | Intervention | Reduction |
| --- | ---: | ---: | ---: |
| Wall time | 3.182012894 s | 1.773757982 s | **44.26%** |
| Child user + system CPU | 5.287418500 s | 3.4722364995 s | 34.33% |
| Tactic execution | 2.215 s | 0.7595 s | **65.71%** |
| Typeclass inference | 0.5135 s | 0.5025 s | 2.14% |

The measured invocation was a full strict compile with `--profile`, on Lean 4.33.1 with the recorded warm `Spec.olean`. Call order was A, A, A, B, B, A. The first two A calls measure same-source variation. The extra traced A and B invocations used additional profiler options and stay outside the ordinary medians.

| Call | Arm | Wall (s) | Child CPU (s) | Tactic time (s) |
| --- | --- | ---: | ---: | ---: |
| 1 · same-source | A | 4.140340994 | 5.370668000 | 2.220 |
| 2 · same-source | A | 3.259336731 | 5.430715999 | 2.340 |
| 3 · forward baseline | A | 3.080618216 | 5.141842000 | 2.190 |
| 4 · forward intervention | B | 1.763484339 | 3.460007000 | 0.757 |
| 5 · reversed intervention | B | 1.784031625 | 3.484465999 | 0.762 |
| 6 · reversed baseline | A | 3.104689057 | 5.204169000 | 2.210 |
| Separate trace | A | 3.520711451 | 6.269828999 | 2.620 |
| Separate trace | B | 1.909654178 | 4.240364000 | 0.940 |

Ordinary wall observations range from 3.081 to 4.140 s for A and 1.763 to 1.784 s for B. Lean's phase figures can overlap. The observation supports a bounded elaboration result for this source pair. [All timings, phases, source hashes and compile exits](../evidence/measurements/primecount-v7.json)

## Verification

All eight retained compile invocations succeeded with `autoImplicit=false` and `warningAsError=true`. Source comparison confines the change to the proof of `step_subset`. The same public theorem `∀ n : Nat, Submission.impl n = primeCountSpec n` is present in both sources. The locked `primeCountSpec` is `Nat.primeCounting`. The selected timing receipt has no separate transitive axiom readback or fresh-checker result, and runtime or checking-time improvements remain unmeasured. [Statement in the baseline](../evidence/sources/primecount/a/Submission.lean#L915) · [Evaluator policy](../evidence/sources/specifications/primecount/config.json)
