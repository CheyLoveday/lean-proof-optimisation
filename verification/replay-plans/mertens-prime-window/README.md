# Replay the Mertens prime-window proof

The selection binds the newly authored Lean source to the frozen
Mertens specification, Lean 4.35.0 and Mathlib at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The lock records all eight
transitive Git dependencies. The two target declarations prove the additive
cancellation theorem and its specialisation to the locked `mertensSpec`.
[Selection and hashes](../mertens-prime-window.json) ·
[Pinned Mathlib toolchain](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/lean-toolchain)

From the repository root, prepare a fresh source bundle and add the two
dependency files. The preparer checks the Lean source hashes before copying.

```sh
bundle=$(mktemp -d)
python3 verification/replay-plans/prepare.py verification/replay-plans/mertens-prime-window.json "$bundle/source"
cp verification/replay-plans/mertens-prime-window/lakefile.toml \
   verification/replay-plans/mertens-prime-window/lake-manifest.json "$bundle/source"
shasum -a 256 "$bundle/source/lakefile.toml" "$bundle/source/lake-manifest.json"
```

Match the two configuration digests to the selection. The hosted odProof
request selects the prepared Mathlib archive with digest
`aae22b4782e2ffe13689e9b57e8772caae150a7022c4394ce23fec09960682d4`
using `--modal-environment`. Use the six-checker and transitive axiom selections
from the plan. Preview with `--check-only` and bind any authorised launch to
that preview and the campaign budget. This document records a replay
selection. An execution receipt carries the observed checker and audit results.

The prepared archive was 2,052,976,805 bytes. The preparation record reports
135,863 inventoried build files and 9,045 jobs up to date in the upstream
offline no-build cache check. These figures identify the historical cache
preparation. Replaying the exact hosted run requires the private archive. The materialised Lake project and pinned public dependencies provide the inputs for a standard Lean build with `lake build Selected` in the prepared source directory. [Pinned Mathlib cache source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Cache/Main.lean) · [Observed hosted verification](../../manifests/mertens-prime-window-4.35.0.json)
