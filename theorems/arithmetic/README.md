# Arithmetic representations, transport and obstructions

Several Rule 110 constructions reduce the arithmetic work in an iteration by changing the representation of its state. The exact guarantees are universal equalities with stated domains. Measurements of an implementation's instructions, memory, time, or exports are separate experiments.

| Structure | What it establishes |
| --- | --- |
| [Invariant transport](#invariant-transport-and-lossless-readout) | A one-step commuting square and invariant give exact arbitrary iteration and readout. |
| [Phase conjugacy](#phase-conjugacy-removes-repeated-shifting) | A change of multiplier carries the high bit phase through every iteration. |
| [Projection and product windows](#projection-and-product-windows) | Shift and mask fusion retains the exact low-product carry. |
| [Carry-free decoding](#carry-free-decoding-and-cyclic-multiplication) | Nonoverlapping supports permit a multiply-and-mask decoder on canonical encodings. |
| [Cyclic multiplication and end-around fold](#carry-free-decoding-and-cyclic-multiplication) | A carry bound gives exact wrapped coefficients and exposes the all-one exception to ordinary remainder. |
| [Affine extraction obstruction](#affine-extraction-and-the-reachable-image) | Algebraic degree bounds single-output affine encodings, including the two-step rule restricted to one-step image windows at bit two. |

## Invariant transport and lossless readout

Let $F:S\to S$, $G:Q\to Q$, and $E:S\to Q$. Suppose $P(s)$ implies both $P(Fs)$ and $E(Fs)=G(E s)$. Then for every $t\in\mathbb N$ and $s$ with $P(s)$,

$$E(F^t s)=G^t(E s).$$

The induction transports the next step at $F^t s$, where the invariant still holds. If a readout $D$ satisfies $D(E s)=O(s)$ on $P$, applying it at $F^t s$ gives $D(G^t(E s))=O(F^t s)$. The proof uses the abstract one-step identity without unfolding the arithmetic implementation inside the induction. [Axiom-free transport and readout roots](../../evidence/theorem-sources/arithmetic/kernel/Transport.lean)

If $D(E s)=s$ on the admitted set, equality of encodings implies equality of states, so $E$ is injective there. A representation for the entire dense output may still exploit a narrower seed family, or factor through a smaller observable $O$. A state described by its seed and time shifts the computational burden to readout. The theorem concerns exact recoverability. [Injectivity theorem](../../evidence/theorem-sources/arithmetic/kernel/Transport.lean)

## Phase conjugacy removes repeated shifting

The q3 representation packs one live bit per three-bit lane. For the width-256 constants put

$$
M=8^{256}-1,\qquad C=11+3\,8^{255},\qquad
U=\sum_{i=0}^{255}8^i,\qquad P=4U,\qquad H=2+54\,8^{254}.
$$

Define

$$
T(x)=\big(((Cx\bmod M)+U)\mathbin{\&}P\big)\gg2,
\qquad
T_h(y)=((Hy\bmod M)+U)\mathbin{\&}P.
$$

For **every** natural $x$, $T_h(4x)=4T(x)$. The identity $4H=C+3M$ matches the two modular residues. The mask has its low two bits zero, so dividing the masked value by four and multiplying back loses no bits. Applying the transport argument gives $T_h^t(4x)=4T^t(x)$ for all $t$, allowing a single final normalisation before decoding. The source proves the corresponding general statement for factor $2^e$, a modular multiplier relation and an $e$-aligned mask. [Exact generic and width-256 phase declarations](../../evidence/theorem-sources/arithmetic/kernel/Phase.lean)

![Five example lanes show the shift from positions 0, 3, 6 to 2, 5, 8 and beyond](../../figures/rendered/rule110-arithmetic-phase.svg)

The phase conjugacy is a relation between two arithmetic maps. A complete candidate also needs the initializer bridge, invariant row interpretation, ordinary transition theorem and terminal readout. The recovered q3 package separately establishes canonical decoding, the masked step including the uniform row, and the initializer for seeds below $2^{32}$. Those component receipts leave the full arbitrary-iteration specification adapter unfinished. [Cyclic product receipt](../../evidence/verification/arithmetic/q3/q3-decoder-cyclic-product-receipt.json) · [Masked-step receipt](../../evidence/verification/arithmetic/q3/q3-masked-step-receipt.json) · [Initialiser receipt](../../evidence/verification/arithmetic/q3/q3-initializer-to-spec-receipt.json)

## Projection and product windows

For arbitrary naturals $x,m,a,s,t$,

$$
((x\gg s)\mathbin{\&}m)\ll s=x\mathbin{\&}(m\ll s),\qquad
\big(((x\gg s)\mathbin{\&}m)a\big)\gg t
=\big((x\mathbin{\&}(m\ll s))a\big)\gg(s+t).
$$

Checking the first equality bit by bit isolates an exact factor of $2^s$. Pull that factor through the multiplication before shifting the product. The general forms include fixed OR overrides and the q3 shift parameters. Connecting a generic projection to a concrete imported initializer also requires exact constant and definition matches. [Projection lemmas](../../evidence/theorem-sources/arithmetic/kernel/Projection.lean)

For a positive divisor $b$, write $x=bq+r$ with $0\leq r<b$. Then

$$
\left\lfloor\frac {xa}{b}\right\rfloor
=qa+\left\lfloor\frac {ra}{b}\right\rfloor .
$$

For a window of $k$ bits, the correction survives projection unless it vanishes modulo $2^k$. For $x=a=3$ and $b=4$ the actual quotient is two and the quotient from dropping $r$ is zero. This boundary rejects truncation before multiplication without a carry argument. [Carry correction and counterexample](../../evidence/theorem-sources/arithmetic/kernel/ProductWindow.lean)

## Carry-free decoding and cyclic multiplication

### Group doubling on a canonical grid

Let $n>0$, $2n\mid256$, $x_i\in\{0,1\}$, $c_n(i)=(i\bmod n)+3n\lfloor i/n\rfloor$, and $E_{n,p}(x)=\sum_{i<256} x_i2^{p+c_n(i)}$. A mask $A(n,p)$ selects the $2n$ consecutive bits beginning at $p+2n+6nj$ for each $0\le j<256/(2n)$.

$$
\big(E_{n,p}(x)(1+2^{2n})\big)\mathbin{\&}A(n,p)=E_{2n,p+2n}(x).
$$

The support residues in the unshifted and shifted copies lie in $[0,n)$ and $[2n,3n)$ modulo $3n$. Their addition therefore cannot carry. For $i=2nj+r$, the mask retains the bit from the shifted copy when $r<n$, and the unshifted copy when $r\ge n$. In both cases its position is $p+6nj+2n+r$. Iterating with $n=1,2,4,\ldots,128$ gathers the 256 bits at a fixed terminal phase. This is a mathematical proof; the Lean implementation of this multiplier stage remains open. The separately checked shift/mask decoder concerns canonical compact words. The off-grid input five distinguishes that decoder from the multiplier variant. [Checked canonical decoder](../../evidence/theorem-sources/arithmetic/q3/Q3DecoderBounds.lean)

### Cyclic coefficients and the all-one row

Fix $N>0$, boolean digits $x_i$, $X=\sum_{i<N}x_i8^i$, $R=8^N$, and $C_N=3+8+3\,8^{N-1}$. With indices read cyclically, let

$$
D=\sum_{i<N}(x_{i-1}+3x_i+3x_{i+1})8^i .
$$

The exact end-around fold of $XC_N$ is

$$(XC_N\bmod R)+\lfloor XC_N/R\rfloor=D.$$

For $N\ge2$, expanding the product gives coefficients at most seven, so splitting at $R$ cuts between digits. Adding each high digit back to the matching low position gives the stated cyclic coefficient, also at most seven. For $N=1$ the two cases reduce to folding $14x_0$ at eight, with result $7x_0$. The all-one row gives $D=R-1$ even though $D\bmod(R-1)=0$. The exact fold and the ordinary modular remainder require separate reasoning.

The positive-width Lean cyclic product lemma establishes the **congruence** with cyclic coefficients modulo $R-1$. The width-256 masked-step proof covers the all-one row separately. The precise single-fold formula above has an ordinary mathematical proof and awaits Lean integration. [Cyclic product](../../evidence/theorem-sources/arithmetic/q3/Q3Product.lean) · [All-one and arbitrary-row masked step](../../evidence/theorem-sources/arithmetic/q3/Q3MaskedStep.lean)

## Affine extraction and the reachable image

For an affine integer sum on Boolean variables, the algebraic degree of bit $j$ is at most $2^j$. Work over $\mathbb F_2$ and let $T$ shift functions on integers modulo $2^{j+1}$. Adding $2^j$ toggles bit $j$. In characteristic two this gives $(1+T)^{2^j}$ applied to the bit function equal to the constant one, and one further difference gives zero. Every mixed difference with integer step $w$ contains a factor $1+T$ because $1+T^w$ is divisible by it after reducing $w$ modulo the period. Hence each mixed difference of order above $2^j$ vanishes. The exact 32-entry two-step Rule 110 truth table has degree five. A single affine bit-two expression has degree at most four and cannot implement that truth table.

Restriction to the one-step image still gives an obstruction. Every four-cell window has a local predecessor, and the only excluded five-cell word is `01010`. A successful seven-bit predecessor embeds in the 256-cell ring. Thus the local image contains each of the following four-dimensional cubes, on which the two-step Rule 110 fourth XOR parities are:

| Cube | Fourth parity |
| --- | --- |
| Vary $a,b,c,d$ with $e=1$ | 1 |
| Vary $b,c,d,e$ with $a=1$ | 1 |
| Vary $a,c,d,e$ with $b=0$ | 0 |

For bit two of an affine integer sum, the fourth mixed XOR difference is the product of the four slope parities. Indeed, modulo $(1+T)^2$ each step factor is $(w\bmod2)(1+T)$. Multiplying four such factors and applying to bit two kills all terms with at least five powers of $1+T$, leaving the asserted product. The first two cubes force all five slope parities to be one, contradicting the third cube. This proof excludes one affine sum followed by extracting bit two, including signed integer coefficients.

**Formal scope.** The compiled declaration `no_image_agreement_of_fourth_parity_law` assumes the explicitly defined `FourthParityLaw` of its Boolean circuit and proves failure of agreement on the local image. The cube parities and their image membership have audited Lean declarations. The general affine-arithmetic fourth-difference law and its connection to `FourthParityLaw` still require Lean formalisation. Higher output bits, multiple arithmetic outputs and nonlinear circuits are separate search spaces. [Conditional theorem and cube checks](../../evidence/theorem-sources/arithmetic/kernel/ImageObstruction.lean) · [Finite controls](../../evidence/verification/arithmetic/image_obstruction_checks.json)

## Evidence boundary

The initial arithmetic kernel package records historical Lean 4.33.1 compilation of **40** roots, with an empty axiom list or a subset of `propext` and `Quot.sound` for each. The 45 further q3 records bind source, compiler exit reports and transitive axiom lists from the initializer-to-spec gate. The earlier q3 stages preserve the development path with separate receipts. These records keep universal step theorems, finite control, exact composition and downstream performance claims distinct. [40-root receipt](../../evidence/verification/arithmetic/kernel-4.33.1-receipt.json) · [45-root receipt](../../evidence/verification/arithmetic/q3/q3-initializer-to-spec-receipt.json) · [Source origins](../../evidence/verification/arithmetic/source-origins.json)
