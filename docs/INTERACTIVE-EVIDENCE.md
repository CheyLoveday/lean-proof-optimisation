# Interactive overview evidence

[Open the interactive overview](https://cheyloveday.github.io/lean-proof-optimisation/) · [Historical observations](../RESULTS.md) · [Rule 110 proof](../theorems/rule110/RING-WIDTHS.md)

The [published data file](data/interactive.json) gives the configuration matrix, the recorded finite-check scope, the raw time and memory samples for the two selected Lean rounds, and the exact vectors used by the Pareto view. The HTML, CSS and JavaScript under this directory are the editable source of the GitHub Pages overview. The JSON is a generated, derived record. Its source paths, revisions and SHA-256 values appear in the file. The [artefact manifest](../evidence/manifest.json) binds the public files to their hashes.

## Design grid

The mathematical input is a packed integer specifying a seed and an update count for a 256-cell Rule 110 ring. Each design chooses a block width, bit gathering operation, lane spacing, form of the constants, way to produce the next packed input, block assembly, Boolean update expression and state representation.

The reconstructed matrix contains 1,056 source-distinct configurations. Its 11 valid width/gather pairs cross 96 combinations of the other six settings. Butterfly gather is available at widths 8, 16, 32, 64, 128 and 256. Multiplication gather is present at widths 8, 16 and 32, and scalar gather at widths 8 and 16. The matrix is frozen at Workbench revision `506772954fb8569f0a23b5337972d9cf0674a809`. Each grid row in the public extract ends with the historical configuration ID and generated source SHA-256.

## Finite output checks

The historical Python check compared the model of each configuration against a reference that built the initial row one site at a time and updated the whole 256-bit ring with shifts and Boolean operations on the Cartesian product of seeds `0, 1, 2147483648, 4294967295, 123456789` and update counts `0, 1, 2, 4, 8`. Its report records 26,400 matches and zero mismatches. The two ways of writing constants in Lean shared a numerical model in Python. The count describes configuration/input checks. The supplied extract records the seed and depth set, completion status, and hashes of the original report and code. Full generated trial code and raw reduction exports stay in the Workbench archive, so the public dataset supports inspection and aggregation of historical evidence. Universal correctness for the proof-free trials remains a separate obligation.

A [separate review receipt](../evidence/verification/rule110/sweep-reference-review.json) records a fresh check against a cell-by-cell implementation of the [locked specification](../evidence/theorem-sources/rule110/Spec.lean). It independently constructed the five starting rows and matched all 26,400 full model outputs. Reversing the neighbours or truncating the seed mixer too early changed the results. This review exercised the archived Python models. Lean replay timings come from the two historical rounds below.

## Local Lean replay

The first round timed 32 selected configurations and the widening round timed eight additional configurations. Both rounds used Lean 4.33.1 with the locked timer. Each design had three complete replays on each of three packed inputs representing 2, 4 and 8 updates. Each round also rejected a deliberately incorrect output before timing. The extract joins the grid, summary and timed rows by exact configuration ID, all eight parameter values and generated-source SHA-256.

Total time is the sum of the three per-input median wall times. Peak resident memory is the highest of the nine replay peaks. The original records call their memory field `peak_rss_kb`. The viewer reports the Linux values in KiB and matches the per-input maxima recorded by the run. Instruction counts were unmeasured in these two rounds.

With gather, constants, assembly, update expression and state fixed, the widening round compares 128 and 256 cells at two spacings and two ways to form the packed input. The 256-cell design had a lower observed time in each of those four pairs. The alternative at 256 cells and 64-bit spacing that rebuilds the packed input trades 28,113 ns of additional summed replay time for 176 KiB less peak replay memory. Small gaps may reflect timing variation. The 40 designs are a selected subset, so the full grid's resource frontier remains unknown.

## Follow-up experiments

- **Bit operators.** A follow-up held 256-cell blocks and 64-bit spacing fixed and used four A/B/B/A cycles per input to compare operator notation with direct `Nat` operation calls in the mixer and gather. The six paired input medians were lower for the direct calls across the two tested ways of forming packed input.
- **Two changes at once.** The four-way initializer comparison interleaved the four programs on six inputs. Folding the packed constant and hoisting repeated work together gave the lowest sum of per-case medians in that comparison. A separate same-source four-label panel characterised variation. Zero of six cases passed the historical positive-interaction screen. The data file retains the real and null summaries used in that screen.
- **Grouped updates.** The [Apple screen](../evidence/measurements/recovered/r110-052-search-blocks.json) prompted a check of the halo2 design on Linux. The first two retained six-input Linux Callgrind repeats with copy controls saved 5,190 and 6,975 aggregate instruction references against their matched reference. Both two-update inputs individually used more instructions in each repeat. Both aggregates and each case can be calculated from the public extract.

The other discovery routes use the [finite ring checks](../evidence/verification/second-pass/rule110-ring-widths.json), [reachable-image obstruction](../theorems/arithmetic/README.md) and [Mertens proof and controls](../theorems/number-theory/PRIME-WINDOW.md).

## Pareto comparisons

The viewer minimises each selected resource within one named cohort. A point is dominated if another measured design uses no more of any selected resource and strictly less of at least one. Tied vectors remain on the same frontier. A design with a missing selected dimension is outside that comparison. On three-resource comparisons, the plot displays two axes and markers use all three resources for membership. The recorded sources for Mertens, Permanent and SHA-256 and their metric definitions are summarised under [comparable resource frontiers](../evidence/EXPERIMENT-SCOPE.md#comparable-resource-frontiers).

Use **Link to this configuration** in the explorer to share the exact design. **Link to this comparison** restores the cohort, selected design, resource axes and frontier filter. [Timed Rule 110 example](https://cheyloveday.github.io/lean-proof-optimisation/#explorer?design=9cc9c731636c9a45) · [Permanent time and memory example](https://cheyloveday.github.io/lean-proof-optimisation/#pareto?cohort=permanent&design=l3&resources=xy&frontier=1)

## Research games

- [Find the previous row](https://cheyloveday.github.io/lean-proof-optimisation/#games/predecessor) accepts any row whose synchronous update matches the target on a ring. A second calculation counts closed walks on the four pairs of bits. A forbidden word and a target with an open path but no closed path illustrate different reasons a predecessor can be impossible. The [counting theorem](../theorems/rule110/README.md#labelled-paths-and-weighted-predecessor-counts) applies to positive widths.
- [Cancel the sum](https://cheyloveday.github.io/lean-proof-optimisation/#games/cancellation) asks which indices remain after pairing multiples. With endpoint 10 and multiplier 2, even a surviving index with Möbius weight zero belongs in the window. The composite round lets the reader find the window and compare it with the full sum. The [prime-window proof](../theorems/number-theory/PRIME-WINDOW.md) explains both outcomes.
- [Choose the trade-off](https://cheyloveday.github.io/lean-proof-optimisation/#games/pareto) uses recorded SHA-256, Permanent and Mertens comparisons. The budgets are game scenarios expressed in the original units. Replay changes the budgets while retaining exactly the same observations.

## Reproduce the reading view and data

Serve the checked-in files directly with:

```sh
python3 -m http.server --bind 127.0.0.1 --directory docs 8000
```

The [data export script](../verification/extract_interactive_sweep.py) reads only the pinned Git blobs. With authorised access to those Workbench revisions, regenerate the JSON to a separate path and compare it byte for byte:

```sh
python3 verification/extract_interactive_sweep.py /path/to/lean-kernel-workbench /tmp/interactive.json
cmp docs/data/interactive.json /tmp/interactive.json
```

To repeat the later cell-by-cell review against the pinned Workbench model, run:

```sh
python3 verification/check_rule110_sweep_reference.py /path/to/lean-kernel-workbench --output /tmp/sweep-reference-review.json
cmp /tmp/sweep-reference-review.json evidence/verification/rule110/sweep-reference-review.json
```

To recalculate the resource comparisons from public files, run `python3 verification/check_interactive_data.py` with Python 3.10 or newer. It validates the design grid and the finite-check receipt, recomputes replay time and memory from the individual samples, checks the Mertens, Permanent and SHA-256 vectors against their linked receipts and lists the five observed frontiers.

With Node.js 24, check the predecessor counts and resource choices using `node --test verification/test_*_game.mjs`. With the preview running on port 8000 and Playwright and Chromium installed, `node verification/check_games_browser.cjs http://127.0.0.1:8000/` exercises the 13 rounds, shared evidence links, keyboard navigation, narrow layouts and reading without JavaScript.

Public aggregation requires no Lean installation. Repeating the original Lean or Python runs requires the pinned inputs described above. The [verification guide](../REPRODUCIBILITY.md) covers the separate Lean proof and checker records. See [attribution and rights](../NOTICE.md) for the Workbench and upstream terms.

GitHub Pages serves the static `main:/docs` publishing source and `.nojekyll` selects direct serving. [GitHub Pages publishing source documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site)
