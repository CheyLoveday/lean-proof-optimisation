# Lean verification outcomes

## Historical Lean 4.33.1

| Package | Retained scope |
| --- | --- |
| [Rule 110 first principles](../../evidence/verification/rule110/first-principles/receipt.json) | 15 named roots with recorded transitive axioms and exact source identities |
| [Rule 110 global dynamics](../../evidence/verification/rule110/global-dynamics/receipt.json) | 47 principal roots, with separately retained finite replay |
| [Arithmetic kernel](../../evidence/verification/arithmetic/kernel-4.33.1-receipt.json) | 40 roots, including the explicitly conditional image obstruction |
| [Additional q3 package](../../evidence/verification/arithmetic/q3/q3-initializer-to-spec-receipt.json) | 45 source-bound theorem rows, with some raw compiler logs unavailable |
| [Cross-family receipts](../../evidence/verification/families/README.md) | Named case-study proof, axiom and available replay scopes |

## New Lean 4.35.0 execution on Modal

Both proof-only packages passed the candidate build, export, declaration inventory, coverage reconciliation, all six checker stages and strict axiom audit. The post-run odProof inspection verified each acquired receipt against its separately retained expected request. Modal teardown was confirmed for both workers. The new packages used the exact planned proof bytes with a separate 4.35.0 Lake wrapper.

| Package | Named roots | Observed aggregate axiom set | Evidence |
| --- | ---: | --- | --- |
| First principles | 5 | `propext`, `Quot.sound`, `Classical.choice` | [Manifest](first-principles-4.35.0.json) · [Native check output](first-principles-upstream-check.txt) |
| Arithmetic transport | 6 | `propext`, `Quot.sound` | [Manifest](arithmetic-transport-4.35.0.json) · [Native check output](arithmetic-transport-upstream-check.txt) |

![Verification stages from source freeze to scoped receipt, with separate failure and reference-comparison paths](../../figures/rendered/verification-states.svg)

The checkers share an exported proof representation. The archive records no independent reference comparison for these runs. The historical global-dynamics, full arithmetic and cross-family packages keep their original scope. [Exact input plans](../replay-plans/README.md)

## Platform, acquisition and budget boundaries

The controller was odProof revision `cecb980fe7c3c7573418027e3a7b05002fdda442` with Modal SDK **1.6.4**. Official API and resource documentation checked on 1 December 2026 confirmed timeout and execution limits, CPU in physical cores, memory in MiB, explicit Volume commit for durability and independent terminal polling. The installed SDK's method signatures were checked as well. The workers used existing resources, blocked outbound networks, separate run prefixes and scoped 20-minute leases. The inspected receipt and actual execution bundle have their own digests. The preview's matching selection digest binds the intended inputs. [Sandbox API](https://modal.com/docs/sdk/py/latest/Sandbox) · [Resource guide](https://modal.com/docs/guide/sandbox-resources) · [Volume API](https://modal.com/docs/sdk/py/latest/Volume) · [Pricing](https://modal.com/pricing)

The default workspace lookup refused the unavailable app before any Sandbox creation. An attempt under the correct profile then received an image access denial. Exact-name recovery found no Sandbox for either denial, and no corresponding provider metering rows had posted at the recorded query time. The subsequent previews switched to the existing image and Volume previously used by odProof's later qualification. The two successful VMs had **$0.04626228** in observed compute from exact run tags under the authorised **$15** campaign ceiling. The earlier post-request refusals and possible storage or transfer charges remain reserved pending billing reconciliation. A compute observation is separate from the final invoice.

## Second-pass verification

Two further Lean 4.35.0 packages completed the six-checker and strict axiom gates. Their readbacks bind seven named declarations and preserve the first Rule 110 build diagnostics and the exact sandbox compute meter. [Mertens](mertens-prime-window-4.35.0.json) · [Rule 110](rule110-second-pass-4.35.0.json) · [Campaign](second-pass-campaign.json) · [Interpretation](../SECOND-PASS.md)

## Rule 110 across ring widths

The four-root completion verifies exact preperiod two and least period $6m$ for every width $4m\ge12$ under the frozen list update. The named-root manifest also binds the cyclic list bridge, the local update table and the marker table. [Manifest](rule110-all-widths-4.35.0.json) · [Printed theorem and axioms](rule110-all-widths-4.35.0-build.txt) · [Campaign and build attempts](rule110-all-widths-campaign.json)

## Packed Partition

The proof-only Modal run verifies `PackedPartition.eval_correct` in Lean 4.35.0. All six checkers passed on the candidate export. The seven roots include the radix-two carry control and the calculation at zero, both axiom free. The coverage record reports 160 project declarations and the strict audit reports `propext` and `Quot.sound` across the export. [Manifest](packed-partition-4.35.0.json) · [Verified source packet](../../evidence/verification/partition/packed-partition-research.zip) · [Replay plan](../replay-plans/packed-partition.json)
