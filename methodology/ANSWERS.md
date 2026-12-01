# Worked answers to the strategy exercises

[Return to the six strategies](STRATEGIES.md)

## One-sided influence

By induction, $(G^t x)_i=\bigvee_{j=i-t}^i x_j$. In the step from $t$ to $t+1$, take the union of the intervals ending at $i-1$ and $i$. Against the all-zero input, placing a one at either endpoint gives output one. For $t=0$, the endpoints coincide and the same comparison suffices. On a width-one ring every index denotes the same cell, so $G$ is the identity and a single bit always determines the result. [Strategy](STRATEGIES.md#prove-the-endpoint-matters)

## Cyclic XOR labels

Choose $x_0\in\{0,1\}$ and propagate by $x_{i+1}=x_i\oplus y_i$. At the cut, $x_n=x_0\oplus\bigoplus_i y_i$ must equal $x_0$. If the XOR of the labels is zero, both choices give a distinct solution. Otherwise neither closes. The count is two or zero, including for width one, when the sole edge necessarily has label zero. [Strategy](STRATEGIES.md#recover-the-global-object-from-a-closed-path)

## Weighted cancellation

The surviving indices satisfy $k>4$ and $3\nmid k$, giving $5,7,8,10,11$. Their weights sum to $41$. The pair $(4,12)$ cancels at the endpoint. The other pairs are $(1,3)$ and $(2,6)$, and 9 has zero weight. [Strategy](STRATEGIES.md#cancel-or-prune-before-iterating)

## Streaming triple sums

Wait until two items have arrived. Before consuming the next integer $z$, let the state $(u,v)$ be the last two items in order. Emit $u+v+z$ and replace the state with $(v,z)$. The initial pair satisfies the invariant and the update preserves it. The histories $(0,1)$ and $(2,1)$ share the same last item, but appending zero emits 1 and 3 respectively. [Strategy](STRATEGIES.md#carry-the-information-needed-by-the-next-step)

## Packing a polynomial product

The ascending coefficient list is $1,3,3,2$. The smallest radix is 4 because a digit 3 must fit. At radix 3 the degree-one coefficient 3 becomes digit 0 and contributes a carry into degree two. The next coefficient rises to 4 and also carries. This is a failure of the direct digit readout. [Strategy](STRATEGIES.md#bound-intermediate-coefficients-before-packing)

## Lean constructors and certificate closure

Use `Or.inr (Or.inl hC)`. The outer constructor selects the right disjunction and the inner constructor selects its left component. A known proof of $C$ supplies the leaf.

In the graph, `g` disappears and `g'` is added. Both `a` and `s` stay reachable, via the replacement and via `h` respectively. Equal reachable-name counts leave the byte comparison open. With fixed roots, exporter and environment, inspect the resulting serialised correctness-export bytes for both arms and verify the protected implementation separately. Elaborator wall time and replay instructions answer separate questions. [Strategy](STRATEGIES.md#construct-the-witness-and-inspect-its-dependencies)
