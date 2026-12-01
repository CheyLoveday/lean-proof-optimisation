# Cancel a summation along prime multiples

For a prime $p$ and a natural number $n$, the Mertens sum satisfies
$$
M(n)=\sum_{1\le k\le n}\mu(k)
=\sum_{\substack{1\le k\le n\\p\nmid k,\ pk>n}}\mu(k).
$$
The same formula becomes the odd-half identity when $p=2$. At $n=0$, both sums are empty. The locked specification includes $0$ with $\mu(0)=0$. [Locked Lean specification](../../evidence/sources/specifications/mertens/Spec.lean)

## See the cancellation at ten

At $n=10$ and $p=2$, match $1$ with $2$, $3$ with $6$, and $5$ with $10$. Each pair cancels. The leftover multiples $4$ and $8$ have Möbius weight zero. The unpaired odd indices are $7$ and $9$, which contribute $-1$ and $0$. The full ten-term sum therefore equals $-1$, and only two terms need to be evaluated after the reduction.

## A reusable cancellation lemma

Let $p\ge2$ be an integer and let $w$ assign weights in an additive commutative group to positive integers. Assume for all positive $k$ that $w(pk)=-w(k)$ whenever $p\nmid k$, and $w(k)=0$ whenever $p^2\mid k$. Then the same window identity holds with $w$ in place of $\mu$.

1. **Split by divisibility.** Partition $1,\ldots,n$ into indices indivisible by $p$, indices divisible by $p$ alone, and indices divisible by $p^2$. The last class contributes zero.
2. **Match the first two classes.** From the first class take each $k$ with $pk\le n$ and send it to $pk$. This is a bijection onto the second class. Multiplication by $p>0$ is injective. If $j=pk$ lies in the second class, then $1\le k\le j\le n$. Also, $p\nmid k$, because $p\mid k$ would give $p^2\mid j$. Conversely, $p^2\mid pk$ would imply $p\mid k$ by cancellation.
3. **Cancel.** Every matched pair has total weight zero. The remaining indices are exactly those indivisible by $p$ with $pk>n$. The strict inequality discards the pair whose second member is exactly $n$.

For Möbius weights, $p\nmid k$ implies $\gcd(p,k)=1$ by primality. Multiplicativity and $\mu(p)=-1$ give the pair rule. A multiple of $p^2$ is nonsquarefree, giving the zero rule. The pairing argument itself uses $p\ge2$. Primality enters when establishing the two rules for $\mu$. [Möbius multiplicativity](https://dlmf.nist.gov/27.3.E1) · [Möbius definition](https://dlmf.nist.gov/27.2.E12)

## Where the strategy breaks

For $p=4$ and $n=4$, the proposed window gives $\mu(2)+\mu(3)=-2$, while $M(4)=-1$. The weight of 4 is zero, so it cannot cancel the weight of 1. At $p=2,n=2$, allowing $pk=n$ in the surviving window keeps 1 even though the pair $(1,2)$ cancels. The retained exact checks also drop each weight hypothesis separately and exhibit a failure. [Control code](../../evidence/verification/second-pass/mertens_prime_window.py) · [Control results](../../evidence/verification/second-pass/mertens-prime-window.json)

The proof supplies a prime-parameter identity and a reusable pairing lemma. The existing Lean case proves the $p=2$ instance. The recorded 60.28% instruction reduction belongs to that particular stride-two implementation on six local inputs. The second-pass Lean qualification has its own record. [Original Lean routes and measurement](../../case-studies/mertens/README.md) · [Second-pass verification](../../verification/SECOND-PASS.md)
