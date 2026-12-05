# Attribution and licences

Lean Proof Optimisation presents research from Chey Loveday's Lean Kernel Workbench. The retained experimental work and evidence consolidation used Open Math OS. Codex prepared the release text, portable evidence records, figures and local verification using the pinned ODSkills guidance. [Open Math OS](https://www.openmathmodel.org/) · [ODSkills revision](https://github.com/CheyLoveday/odskills-public/tree/90be14e2acfd2cb33a3d6438aca0d202597be442)

| Material | Attribution and terms |
| --- | --- |
| Locked specifications and evaluator configuration | Exact files from SAIR Foundation's Lean Kernel Challenge at `940f0a2ead23ef70ab1387edabb347e629111edd`. See the [upstream licence](licenses/SAIR-Lean-Kernel-Challenge.txt). |
| Lean declaration content in retained exports | Lean and its contributors at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. See the [Lean licence](licenses/Lean.txt). Specification declarations are also attributed to SAIR Foundation. |
| Mathlib dependency | Mathlib contributors at historical revision `0df444a360eaa60ab8c11dca51a86af692955474` and at the Mertens replay revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [included licence](licenses/Mathlib.txt) matches both revisions. |
| Original Workbench submissions, measurements, figures and release text | The owner cleared these materials for public redistribution in this repository. Rights in the original materials remain reserved to their holders. The upstream licence texts apply to the corresponding upstream material. |

The [artefact manifest](evidence/manifest.json) records exact copying and derived records separately. Historical paths in that manifest identify inputs in the frozen archive. Headline numerical comparisons link to repository-relative records. The [reproducibility guide](REPRODUCIBILITY.md) identifies the scope of those records and the prerequisites for replay.

## Theorem-first edition

This edition retains source and evidence from the consolidated Workbench programme. The [exact origin manifest](evidence/manifest.json) gives per-file SHA-256, role and redistribution basis. The original [reader and evidence set](evidence/verification/initial-snapshot/manifest.json) keeps its own retained metadata. Historical mathematical techniques and standard results carry no priority claim.

- The exact Rule 110 locked specification and the additional frozen challenge specifications and configurations are attributed to SAIR Foundation under the included [Apache 2.0 terms](licenses/SAIR-Lean-Kernel-Challenge.txt).
- The owner cleared the contest submissions, proof exports and Open Math OS records included in this edition for public redistribution. The existing rights reservation applies to original Workbench code, proofs, writing, figures and data. [Owner decision](READINESS.md#owner-sign-off-before-public-visibility)
- The packed Partition packet retains the SAIR specification. The exact-value polynomial discriminant replay packet also includes SAIR specification and timer material and declaration exports from Lean 4.33.1. It carries the corresponding [SAIR licence](licenses/SAIR-Lean-Kernel-Challenge.txt) and [Lean licence](licenses/Lean.txt).
- The proposed changes to the ODSkills contribution packages are attributed to the existing MIT-licensed library. The exact [upstream licence](licenses/ODSkills.txt) accompanies the local patch. The contribution discussion records AI assistance and keeps public maintainer decisions attributable to their authors.
