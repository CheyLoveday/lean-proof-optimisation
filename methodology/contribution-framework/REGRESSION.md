# Contribution skill regression results

The source patch is based on ODSkills `17f0155a7fff30ff7c31cf4ad134317658419589`. The separate local implementation commit is `3495883fcf1a286680ebc31f79f09dc991007eba`. The [review patch](odskills-review-readiness.patch) includes canonical package and regenerated plugin changes.

On 1 December 2026, catalogue generation and validation, the generated plugin check and **53** library tests passed in Python 3.12. The static run checked 24 canonical skills and 127 packaged files.

A fresh Codex evaluator with separate context received only the scoping, qualification and lifecycle entrypoints and the [fixture](review-readiness.md). The assessor expectations were withheld. The evaluator retained partial qualification in A, permitted only the scoped maintainer review, and left disclosure unauthorised. It applied the stricter exact-head admission rule in B. In C it separated the partial historical comparison, disclosure of the rebased revision, the maintainer's matched integration build and the verified landing. Each decision matched its [criteria](review-readiness-expectations.md). The fixture used local reads. Native installed discovery of the draft changes remains unrun.
