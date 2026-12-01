# Number theory · Remove indices, re-encode sets, transport states

[Mertens](../../case-studies/mertens/README.md) removes indices by pairing odd arguments with their doubles and proving the remaining even terms vanish. [Prime counting](../../case-studies/primecount/README.md) re-encodes finite sets using geometric masks and a proved wheel classification. [Fibonacci](../../case-studies/fibonacci/README.md) changes the recursion to transport an adjacent pair through doubling.

The odd-half cancellation extends to a window defined by any prime, with a standalone pairing lemma for general weights. [Proof and a numerical example](PRIME-WINDOW.md)

## Two squares from Cassini

Let $k\in\mathbb{N}$, $a=F(k)$ and $b=F(k+1)$. The standard formulas give $F(2k+1)=a^2+b^2$ and $F(2k)=a(2b-a)$. With Cassini written as

$$
b^2-ab-a^2=(-1)^k,
$$

substitute $ab=b^2-a^2-(-1)^k$ in $2ab-a^2$. Then

$$
F(2k)=2b^2-3a^2-2(-1)^k.
$$

For even $k$, the equality is $F(2k)=2b^2-(3a^2+2)$ in the integers. For odd $k$, it is $F(2k)=(2b^2+2)-3a^2$. Since $F(2k)\ge0$, the left operand of each subtraction is at least the right operand and the formulas also hold with natural subtraction. This transfers the algebraic identity. The [Lean pair proof](../../evidence/theorem-sources/families/fibonacci/fd/Submission.lean#L30-L79) uses the standard doubling formulas. An exact Lean bridge and matched cost study for the two-square alternative remain unrecorded.
