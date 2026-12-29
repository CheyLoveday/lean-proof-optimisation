# The Geometry of Causality

**Information, Dynamics and Verified Computation in Rule 110**

Chey G. A. Loveday · Overdog.ai · December 2026 · Revision 2

Rule 110 has a sharp asymmetric causal cone. A specified one-site perturbation on each ring of width $4m$, $m\ge3$, enters a cycle after two updates with least period $6m$. Closed paths reconstruct cyclic predecessors with exact multiplicities. The paper concludes with the representation and carry proofs behind Halo Four and the measured trade-off between shallow and deeper cases.

The paper treats one family of pulse seeds and a finite benchmark panel. The causal, phase and predecessor results have their own mathematical proofs. The implementation uses a separate representation and composition proof.

## Start here

| Reader | Route |
| --- | --- |
| Start with the worked examples | [Reader’s guide (PDF)](reader-guide.pdf) |
| Read the paper | [Standalone PDF](manuscript.pdf) |
| Follow the mathematics | [Claim map and technical supplement](SUPPLEMENT.md#dynamics-and-reconstruction) |
| Inspect the Lean implementation | [Declaration map, source and checker scope](SUPPLEMENT.md#halo-four-and-the-locked-specification) |
| Inspect the data | [Exact finite results](results.json) and [all 36 historical observations](../../evidence/measurements/recovered/r110-halo4-local.json) |
| Follow Halo Four’s development and competition results | [Rule 110 case study](../../case-studies/rule110/README.md) |
| Reproduce the results or PDF | [Reproduction commands](SUPPLEMENT.md#reproduction) |
| Edit the manuscript | [Publication source, LaTeX](manuscript.tex) |

## Cite this edition

Loveday, Chey G. A. (2026). *The Geometry of Causality: Information, Dynamics and Verified Computation in Rule 110*. Lean Proof Optimisation, December 2026, revision 2. [Artifact identities](SUPPLEMENT.md#version-and-attribution)

`manuscript.tex` is the editable source for this article. The PDF is a generated reading copy. See the [build command](SUPPLEMENT.md#reproduction) and [source SHA-256](SHA256SUMS).

## Reader’s guide source

The reader’s guide introduces the rule, the mathematical results and Halo Four through worked examples. It is a generated reading aid for the article. Its editable source is [build-reader-guide.py](build-reader-guide.py).

From the repository root, build a copy for comparison.

```sh
SOURCE_DATE_EPOCH=1798577873 python3 publications/rule110-geometry/build-reader-guide.py /tmp/rule110-reader-guide.pdf
cmp /tmp/rule110-reader-guide.pdf publications/rule110-geometry/reader-guide.pdf
```

The publication build uses Python 3.12.3, ReportLab 4.4.10 and the Georgia and Arial TrueType fonts supplied with macOS. Use `--fonts-dir` if the same font files are installed in another directory. The source SHA-256 is `7ea5f246d779a92f7a31af5acb3d81e5d136dc58c9c62ebd600633111352a514`.

[Repository overview](../../README.md#start-here)
