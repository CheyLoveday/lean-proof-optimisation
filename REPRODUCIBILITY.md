# Inspect and reproduce the evidence

This repository contains the selected historical proof texts, frozen specifications, supporting receipts, portable measurement extracts and new verification manifests. The [evidence manifest](evidence/manifest.json) gives exact file hashes, byte counts, origin types and rights notes. The [original snapshot](evidence/verification/initial-snapshot/manifest.json) preserves its evidence metadata unchanged.

## Start with integrity and the exact statement

Run from the repository root.

```sh
shasum -a 256 -c evidence/SHA256SUMS
```

Read the [claim-to-Lean crosswalk](verification/CLAIM-CROSSWALK.md) and follow the named declaration to the local Lean file. The [theorem registry](evidence/theorem-registry.jsonl) gives hypotheses, historical source revision and SHA-256, import or declaration-closure scope, transitive axioms and receipt. Whole-module compilation, finite reduction, independent checker replay, protected statement comparison and human review have their own boundaries.

Source-only rows record named declarations from branch history, where a local copy and authoritative elaborated identity may be absent. Their origin is sufficient for inventory metadata. They carry no claimed public reproduction path.

## Recalculate experimental results

Use the exact case records linked from [Results](RESULTS.md). For a reduction, divide the baseline minus intervention by the baseline. For a within-pair median, first subtract each paired A value from its B value. The six-case Mertens sum, 15-case Permanent sum and maximum, prime-count medians, SHA-256 replay and graph counts are independently inspectable.

A donor report or missing raw archive is cited as provenance in the registry. The portable receipts retain selected observations with original hashes and explicit coverage. Reproducing every historical run also needs its tool, retained target artefact and matched environment. [Measurement scope and gaps](evidence/EXPERIMENT-SCOPE.md)

The polynomial discriminant replay packet includes the frozen request with the exact-value target generator and determinant oracle, and the raw return with all twelve Callgrind profiles, native samples and export controls. The receipt binds both tarballs and every measured profile by SHA-256. Divide the runs by input and repeat, then subtract the reference count from the fused count and compare the increase with the absolute reference-to-copy difference. [Replay packet](evidence/measurements/polydisc-exact/replay-files.zip) · [Recorded observations](evidence/measurements/polydisc-exact/observation.json)

To check the public interactive data, run `python3 verification/check_interactive_data.py`. It checks the configuration grid, recalculates the reported times and memory peaks from retained samples, checks the other three resource vectors against their receipts and computes all five observed frontiers. It also confirms that the data file matches the independent finite-check receipt. [Scope and browser checks](docs/INTERACTIVE-EVIDENCE.md#reproduce-the-reading-view-and-data)

## Rebuild the figures and reading copy

The figures use actual Rule 110 definitions, exact finite computations, recorded paired observations and the stated contribution contract. Use Python 3, Matplotlib 3.10.9 for the resource figures and Graphviz 13.0.1 for the contribution and verification diagrams.

```sh
python3 figures/source/rule110_figures.py
python3 figures/source/optimisation_figures.py
dot -Tsvg figures/source/contribution-states.dot -o figures/rendered/contribution-states.svg
dot -Tsvg figures/source/verification-states.dot -o figures/rendered/verification-states.svg
python3 verification/registry_crosswalk.py
shasum -a 256 -c evidence/SHA256SUMS
```

The retained v1 chart has a separate command, `python3 figures/render_sha256.py`. Figures have descriptive alternative text. The exact figure files and authoring scripts are included in the manifest.

## Replay selected Lean packages

The replay plans identify the exact Lean modules, toolchain and named declarations. The plans and source bundle preparer are reader-accessible. The odProof manifests record the executed checker outcomes from the private hosted environment. A full historical Workbench replay can require the original project, lock or cache. [Source preparation](verification/replay-plans/README.md) · [Observed verification](verification/manifests/README.md)

The second pass provides source-bound finite controls for Mertens and the Rule 110 pulse with independent proof and reader review. [Second-pass reproduction commands and verification](verification/SECOND-PASS.md)

For packed Partition, prepare the three exact modules in a new directory and run the finite worked example with Python. The example checker covers 6,607 retained digits, including intermediate rows and shifts. The universal equality is covered by the separate Lean proof. [Replay plan](verification/replay-plans/packed-partition.json) · [Hosted proof receipt](verification/manifests/packed-partition-4.35.0.json)

```sh
python3 verification/replay-plans/prepare.py verification/replay-plans/packed-partition.json /tmp/workbench-packed-partition
python3 evidence/theorem-sources/families/partition/packed-row/check_examples.py
```

## Run the spatial-period example

The twelve-cell rotation exercise needs Python 3 and its standard library. From the repository root run

```sh
python3 theorems/rule110/rotation_example.py
```

The single mark returns in six ticks and the three equally spaced marks return in two. The program also compares its formula with direct rotation on every binary word of widths 1 through 8 and every signed shift from minus the width to the width, for 7,682 finite comparisons. The general proof supplies the extension to arbitrary positive widths. [Mathematical deduction](theorems/rule110/RING-WIDTHS.md#rows-with-spatial-symmetry) · [Executable example](theorems/rule110/rotation_example.py)

## Corpus search and provenance

The [whole-history lexical index](evidence/corpus-lean-declaration-index.jsonl)
records named theorem, lemma and axiom headers from every distinct tracked
Lean blob that matches the scanner. The [coverage record](evidence/corpus-lean-declaration-coverage.json)
and [branch tips](evidence/corpus-refs.tsv) identify the scanned universe. Header
entries are source-level leads. The scanner makes no claim about macro-generated
declarations, elaborated names, mathematical assumptions or acceptance.
Reviewers with research-corpus access can run [the indexer](verification/index_history.py)
against the frozen refs. The file is retained so that public readers can inspect
the search outcome without access to the corpus.
