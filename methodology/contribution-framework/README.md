# Upstream contribution framework

Functional readiness, eligibility to enter maintainer review, authorisation to disclose, and readiness to merge have different authorities and evidence. A repository can accept a transparent draft before integration qualification is complete. That permission has a scope, a revision and an owner.

![Four contribution states with explicit authority and evidence transitions](../../figures/rendered/contribution-states.svg)

| Question | Owning evidence |
| --- | --- |
| Does the contribution establish its intended theorem or behavior? | Exact statement, proof and dependency surface, actual builds/audits and applicable tests |
| May this revision enter maintainer review now? | Target contribution class, pinned policy, and a named maintainer's applicable decision on incomplete lanes |
| May the contributor disclose this exact revision and these receipts? | Owner authorisation and disclosure obligations for the intended venue |
| May this revision merge? Has the change landed? | Accepted current gates or maintainer-owned integration evidence, exact code comparison on the checked revision, and independently observed landing |

## Catalogue assessment

The installed experimental catalogue covers planning, correspondence, profiling, computation, targeted testing and review. A dedicated upstream lifecycle already exists on ODSkills branch `codex/upstream-contribution-skills`, pinned at `17f0155a7fff30ff7c31cf4ad134317658419589`. Those skills cover upstream intake, exact obligation selection, evidence qualification, protected review, drift, precedence of contributor authority and post-review integration. Main and the installed package examined here do not include those three draft packages.

The assessment found one specific gap in the existing wording. A missing required integration gate could be read as barring every stage of review, even after a maintainer explicitly accepts disclosed gaps for review. The [proposed ODSkills patch](odskills-review-readiness.patch) extends the existing packages. It also retains both arm failures when a common unchanged dependency aborts and binds a maintainer-owned check to its own revision and comparison basis. The skills keep proof-preserving optimisation in the existing specialist workflows.

The [shareable regression task](review-readiness.md) abstracts the DZQ evidence into fictional repositories and revisions. The [assessor expectations](review-readiness-expectations.md) distinguish a repository with an explicit exception from one enforcing exact-head admission. A third case exercises drift and a later maintainer-owned match. Static package and catalogue verification and any fresh-context observations are recorded in the [regression results](REGRESSION.md).

[Actual DZQ case](../../CONTRIBUTIONS.md#dzq-integration-follow-up) · [ODSkills contribution branch](https://github.com/CheyLoveday/odskills-public/tree/17f0155a7fff30ff7c31cf4ad134317658419589)
