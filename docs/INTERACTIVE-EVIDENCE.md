# Interactive overview evidence

[Open the interactive overview](https://cheyloveday.github.io/lean-proof-optimisation/) · [Historical observations](../RESULTS.md) · [Rule 110 proof](../theorems/rule110/RING-WIDTHS.md)

The [published data file](data/interactive.json) gives the configuration matrix, the recorded finite-check scope, the raw time and memory samples for the two selected Lean rounds, and the exact vectors used by the Pareto view. The HTML, CSS and JavaScript under this directory are the editable source of the GitHub Pages overview. The JSON is a generated, derived record. Its source paths, revisions and SHA-256 values appear in the file. The [artefact manifest](../evidence/manifest.json) binds the public files to their hashes.

## Design grid

The mathematical input is a packed integer specifying a seed and an update count for a 256-cell Rule 110 ring. Each design chooses a block width, bit gathering operation, lane spacing, form of the constants, way to produce the next packed input, block assembly, Boolean update expression and state representation.

The reconstructed matrix contains 1,056 source-distinct configurations. Its 11 valid width/gather pairs cross 96 combinations of the other six settings. Butterfly gather is available at widths 8, 16, 32, 64, 128 and 256. Multiplication gather is present at widths 8, 16 and 32, and scalar gather at widths 8 and 16. The matrix is frozen at Workbench revision `506772954fb8569f0a23b5337972d9cf0674a809`. Each grid row in the public extract ends with the historical configuration ID and generated source SHA-256.

## Finite output checks

The historical Python check compared the model of each configuration against a cell-by-cell reference on the Cartesian product of seeds `0, 1, 2147483648, 4294967295, 123456789` and update counts `0, 1, 2, 4, 8`. Its report records 26,400 matches and zero mismatches. This is the completion record for those specific Python model checks. The supplied extract records the seed and depth set, completion status, and hashes of the original report and code. Full generated trial code and raw reduction exports stay in the Workbench archive, so the public dataset supports inspection and aggregation of historical evidence. Universal correctness for the proof-free trials remains a separate obligation.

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

The published file is sufficient to recompute every displayed sweep time and memory value, stratify by the factors, and calculate the five observed frontiers. This aggregation requires no Lean installation. The [verification guide](../REPRODUCIBILITY.md) covers the distinct Lean proof and checker records. See [attribution and rights](../NOTICE.md) for the Workbench and upstream terms.

GitHub Pages serves the static `main:/docs` publishing source and `.nojekyll` selects direct serving. [GitHub Pages publishing source documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site)
