# Polynomial discriminant exact-value replay

This panel compares the locked normal resultant and the fused cancellation helper on two degree-24 polynomials in the 15-bit coefficient band. Both compute the full signed integer inside `some`. The exact expected integers come from a full Sylvester determinant. The two deliberately wrong integers retained the same constructor and failed kernel replay. Separate compiled controls exercised `none` and `some 0`.

| Input | Repeat | Reference Ir minus fused Ir | Absolute reference-to-copy Ir | Verdict for input |
| ---: | ---: | ---: | ---: | --- |
| 19337098 | 1 | -3,287,072 | 1,491,509 | more |
| 19337098 | 2 | -2,259,330 | 182,602 | more |
| 0 | 1 | -3,486,496 | 2,358,225 | more |
| 0 | 2 | -2,779,996 | 2,181,838 | more |

A saving qualifies when it clears its own copy difference in both orders. The analogous rule applies to an increase. The copy shows the variation observed in these processes. The results apply to the two tested inputs and this replay setup.

## Retained replay observations

Callgrind counts only the target-declaration replay. Wall and RSS come from separate uninstrumented processes. Export sizes measure the exact target graphs.

| Input | Repeat | Arm | Instruction references (Ir) | Wall (ns) | Peak RSS (KiB) | Export bytes |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 19337098 | 1 | reference | 1,364,795,893 | 174,983,418 | 121,908 | 1,235,613 |
| 19337098 | 1 | fused | 1,368,082,965 | 172,701,163 | 121,632 | 1,240,009 |
| 19337098 | 1 | copy | 1,363,304,384 | 169,229,338 | 121,684 | 1,235,613 |
| 0 | 1 | reference | 1,355,106,250 | 169,323,400 | 121,724 | 1,235,447 |
| 0 | 1 | fused | 1,358,592,746 | 172,278,007 | 122,108 | 1,239,843 |
| 0 | 1 | copy | 1,352,748,025 | 170,558,526 | 121,620 | 1,235,447 |
| 0 | 2 | copy | 1,354,969,477 | 175,624,391 | 122,424 | 1,235,447 |
| 0 | 2 | fused | 1,355,567,635 | 162,186,040 | 121,196 | 1,239,843 |
| 0 | 2 | reference | 1,352,787,639 | 163,222,492 | 121,248 | 1,235,447 |
| 19337098 | 2 | copy | 1,362,751,512 | 169,447,611 | 121,468 | 1,235,613 |
| 19337098 | 2 | fused | 1,364,828,240 | 179,087,689 | 121,552 | 1,240,009 |
| 19337098 | 2 | reference | 1,362,568,910 | 174,029,240 | 121,744 | 1,235,613 |

Request SHA-256 `3cf00797ee1c7afaaa1d46fd7e65519c2e648f8582798ad412333e9663c759c8`.

Raw return SHA-256 `c4130e30825eb5d68db184bed0d352dcbeec713364b58bde46c0a9efe83c78dc`.

The [observation](observation.json) includes both exact signed values, per-profile hashes, tool identities and export digests. The retained research packet contains the frozen request as `request.tar.gz` and the raw return as `attempt/output.tar.gz`.
