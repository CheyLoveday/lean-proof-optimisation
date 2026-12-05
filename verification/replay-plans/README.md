# Replay plans

The two new-toolchain selections use exact Lean source from Workbench commit
`3a2850cd2bb9408623e11089f120c19f58b46844` and the same locked specification for the first-principles package. The separate wrapper selects a dependency-free Lake TOML library under Lean **4.35.0**. Historical experiments retain Lean **4.33.1** and their own gates.

| Plan | Targeted evidence | Historical and new scope |
| --- | --- | --- |
| [First principles](first-principles.json) | Damage identity, influence, two-step persistence, explicit collision and periodic lifting | Five named roots and the selected first-principles dependency package. Global sharpness, least-period proof and predecessor counting are separate modules. |
| [Arithmetic transport](arithmetic-transport.json) | Arbitrary iteration, injectivity, phase conjugacy, exact product window and a truncation counterexample | Six roots across four modules. The conditional affine theorem and q3 pipeline have separate historical evidence. |

Prepare one source bundle with a new destination. This command only copies
verified bytes and writes the Lake configuration.

```sh
python3 verification/replay-plans/prepare.py verification/replay-plans/arithmetic-transport.json /tmp/workbench-arithmetic
```

The plan freezes each source hash, named roots, permitted transitive axioms and
the requested checker set. Readers can prepare each dependency-free package with
the command above and use `lake build Selected` in the resulting directory with Lean
4.35.0. The original hosted runs used a private odProof deployment. The local
manifests preserve their source identities and outcomes.

The ordinary odProof `verify` command uses the
existing approved provider resources, a new result destination, `--modal`,
`--target` per named root, `--axiom-free-control` for listed empty-axiom controls
and `--check-only` for an offline preview. For an authorised launch, use
`--reviewed-preview`, `--campaign-budget` and the selected allocation. Absence
of the independently authored reference project leaves exact elaborated-type
comparison with such a reference `NOT_RUN`. The claim-to-source and
declaration crosswalk is a separate reader audit. [Observed outcomes](../manifests/README.md)

## Second-pass theorem packages

- [Mertens prime window](mertens-prime-window/README.md) uses two named roots with Lean 4.35.0 and an exact Mathlib lock.
- [Rule 110 displacement and small rings](rule110-second-pass.json) uses five named roots with Lean 4.35.0 and the frozen specification. Use the source-bundle preparer above with this selection.

[Observed second-pass outcomes](../SECOND-PASS.md)

The [width-parametric Rule 110 package](rule110-all-widths.json) uses the same preparer and pins the original list specification with three new proof modules. Its principal root proves the exact cycle for every natural `m ≥ 3`. [Observed verification](../manifests/rule110-all-widths-4.35.0.json)

The [packed Partition package](packed-partition.json) pins the specification, the ordinary DP and the packed implementation for Lean 4.35.0. Use the same preparer to recover the recorded Lake inputs. Its principal root proves equality with `partitionSpec` at every natural argument. [Observed verification](../manifests/packed-partition-4.35.0.json)
