# Permanent · Replace a theorem dependency

One local bit lemma reduced the exported correctness certificate of Permanent L5 by **39.53%** and L6 by **39.17%**. Each pair's historical receipt records a byte-identical implementation export.

## What changed

The two implementations compute the same permanent specification using different pruning variants. Each builds support masks whose set bits mark the columns of nonzero row entries. In the cons case of `testBit_maskOf`, the new mask bit comes from `1 <<< p.1`. The original proof reduces that shift to a power of two and uses `Nat.testBit_two_pow`.

```lean
    simp only [maskOf, Nat.testBit_or, testBit_maskOf ps j,
      Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true]
```

The intervention inserts one local proof and changes the reference in that line.

```lean
theorem testBit_two_pow' (n m : Nat) : (2 ^ n).testBit m = decide (n = m) := by
  by_cases h : n = m
  · subst h
    have h1 := Nat.testBit_two_pow_add_eq 0 n
    rw [Nat.add_zero, Nat.zero_testBit] at h1
    rw [h1]
    simp
  · rcases Nat.lt_or_gt_of_ne h with hlt | hlt
    · rw [Nat.testBit_lt_two_pow (Nat.pow_lt_pow_of_lt (by decide) hlt)]
      simp [h]
    · have h' := Nat.testBit_two_pow_add_gt hlt 0
      rw [Nat.add_zero, Nat.zero_testBit] at h'
      rw [h']
      simp [h]
```

```lean
    simp only [maskOf, Nat.testBit_or, testBit_maskOf ps j,
      Nat.one_shiftLeft, testBit_two_pow', Bool.or_eq_true]
```

The proof covers the three possible relations between the exponent `n` and bit position `m`.

1. **Equal.** Adding `2 ^ n` to zero sets bit `n` by `Nat.testBit_two_pow_add_eq`.
2. **`n < m`.** Since `2 ^ n < 2 ^ m`, `Nat.testBit_lt_two_pow` makes bit `m` false.
3. **`m < n`.** Adding `2 ^ n` leaves every bit below `n` unchanged. Apply `Nat.testBit_two_pow_add_gt` to zero.

The local proof supplies the same rewrite in the mask proof. Each complete source diff consists of this helper and its use. [L5 baseline](../evidence/sources/permanent/l5-a/Submission.lean#L32-L41) · [L5 intervention](../evidence/sources/permanent/l5-b/Submission.lean#L30-L59) · [L6 baseline](../evidence/sources/permanent/l6-a/Submission.lean#L32-L41) · [L6 intervention](../evidence/sources/permanent/l6-b/Submission.lean#L30-L59)

## What the exports show

| Quantity | L5 baseline → intervention | L6 baseline → intervention |
| --- | ---: | ---: |
| Correctness export | 5,930,707 → 3,586,568 B | 5,994,409 → 3,646,587 B |
| Reduction | 2,344,139 B (39.53%) | 2,347,822 B (39.17%) |
| Declaration receipt records | 1,675 → 1,059 | 1,684 → 1,067 |
| `Int` receipt records | 240 → 0 | 240 → 0 |
| `Lean.Omega` receipt records | 131 → 0 | 131 → 0 |
| Implementation export, equal in the retained paired receipts | 1,151,654 B | 1,152,061 B |

The exports root at `Submission.impl_correct` and `Submission.impl` under the recorded Lean 4.33.1 and `lean4export` 3.1.0 toolchain. The byte counts and receipt census can be inspected on the included correctness exports. One canonical implementation export is included per variant. Its matching hash and byte count across arms come from the historical identity evidence. [L5 A](../evidence/exports/permanent/l5-correctness-before.ndjson) · [L5 B](../evidence/exports/permanent/l5-correctness-after.ndjson) · [L5 implementation](../evidence/exports/permanent/l5-implementation.ndjson) · [L6 A](../evidence/exports/permanent/l6-correctness-before.ndjson) · [L6 B](../evidence/exports/permanent/l6-correctness-after.ndjson) · [L6 implementation](../evidence/exports/permanent/l6-implementation.ndjson)

The graph traversal finds 720 strict dominated nodes below the replaced lemma in each baseline. The actual replacement removes 675 reachable names per variant and introduces 18 in L5 and 17 in L6. Certificate size, graph reachability and receipt census are three separate quantities. The result measures certificate compression in these two implementations. Checker speed, replay time and peak memory are separate questions. [Worked dependency analysis](../docs/METHODOLOGY.md#worked-example-in-permanent)

## Verification

The locked theorem is `∀ n : Nat, Submission.impl n = permanentSpecN n`. Both arms of each variant historically passed the native `leanchecker --fresh Submission` check. The reported axiom sets were `[propext]` for `impl` and `[propext, Quot.sound]` for `impl_correct`. The L5 result is retained as a report. The L6 evidence includes the identical audit outputs and the two checker statuses. [Specification](../evidence/sources/specifications/permanent/Spec.lean) · [Verification record](../evidence/verification/permanent.json) · [L6 statement and axioms](../evidence/verification/permanent-l6-statement-and-axioms.txt) · [L6 checker statuses](../evidence/verification/permanent-l6-fresh-check.tsv)

The incorrect `decide (n ≤ m)` helper failed compilation. Replacing the helper proof with an axiom compiled and produced a smaller export, but the axiom audit rejected it. The first shorter L6 reconstruction also failed elaboration. The accepted L6 variant uses the exact L5 helper. These controls distinguish certificate size from proof acceptance.
