# What can we prove we don’t need to compute?

Chey Loveday · Eighteen-minute research talk. The five sections include time to read the figures and solve the closing problem. Read the ordinary paragraphs aloud. [Six short talks](README.md) · [Six-minute introduction](six-minutes.md)

## 0:00–5:00 · One pulse, two theorems

I want to give you three numbers. The ring has 256 cells. The rule looks at three cells at a time. The period we get is 384. You can run the calculation and see the row come back. I want to know what lets us say it couldn’t have come back any sooner.

Number the cells from zero. Write one-one-one-zero over and over, then change the one at site zero into a zero. Every cell updates at the same time. Under Rule 110, a cell reading zero-one-one produces a one. A cell reading one-one-one produces a zero. Eight such cases specify the whole update. One way to see the effect of our change is to run the original background alongside it and mark the sites where the two rows differ.

Look at step two. The marked sites are minus one, one and two, where minus one is the last cell on the ring. Look again at step five. The marks are now at one, three and four. They’ve all moved two places to the right. The background at step five is also the background at step two shifted by two. That gives us equality of the whole rows after the shift. Because every site obeys the same local rule, updating commutes with rotating the row. The next three updates carry it another two places.

After 128 of those moves we’ve gone round the ring. That gives a return in 384 updates. Now count the starts of adjacent pairs of zeros. In the three successive phases you find two, three and one. You can rotate the row as much as you like and those counts stay put. A return therefore has to use a whole number of three-step blocks. In the first phase there is exactly one place where three zeros start together. That mark must return to its own site. The first full lap gives the least period.

At step one every zero is isolated, so that row falls outside all three cycle phases. A return to the initial row would also give a return one step later, because the update is deterministic. That excludes both earlier entries. The Lean theorem covers the same seed at every width divisible by four from twelve upwards. The preperiod is two and the least period is six times m on four times m cells. Martínez and colleagues describe the two-site, three-step motion in their work on Rule 110 gliders. Our statement fixes the seed, the entry time and the first return at each of these widths.

Now write the same periodic background along an infinite line and flip only site zero. Ask how far left an input can be and still affect the output at a chosen site. A calculation with three updates shows we need only two sites to the left, and three to the right. Composing those blocks gives a left radius of two thirds of the elapsed steps, rounded up. Our pulse supplies a pair of inputs differing precisely at that left endpoint, after translating the example to the chosen site. Its three phases account for the rounding. The opposite endpoint has a different witness, a single one against an all-zero background. So the very pattern that measures a period on the ring also shows where an influence bound on the line is sharp.

> **Display** Show the travelling orbit, then the input cone. A right-moving difference witnesses a *left input* endpoint of a fixed output. Sharpness here is on the infinite line. [Orbit and prior work](../theorems/rule110/RING-WIDTHS.md#prior-work-and-verification) · [Orbit figure](../figures/rendered/rule110-travelling-orbit.svg) · [Exact cone and two witnesses](../theorems/rule110/README.md#sharp-causal-cone) · [Cone figure](../figures/rendered/rule110-cone-extinction.svg) · [All-width Lean theorem](../theorems/rule110/all-widths/Rule110AllWidths.lean#L151-L175)

## 5:00–8:00 · Which terms survive the sum?

Let’s do a sum where you can see every term. The Mertens sum adds the Möbius weights of the positive integers up to a chosen endpoint. A number with a squared prime factor has weight zero. For the others the sign alternates with the number of distinct prime factors. One has weight plus one, a prime has weight minus one, and a product of two different primes has weight plus one.

Take the endpoint ten. Pair one with two, three with six, and five with ten. Each pair sums to zero. Four and eight are multiples of four and already contribute zero. Only seven and nine are left to evaluate. Seven is prime, nine is a square, and the answer is minus one. The endpoint matters here. Five and ten fit exactly, so both members of that pair have to come out.

What made doubling work? An odd number and two are coprime. Multiplying by two reverses its Möbius weight, including when that weight is zero. Every multiple of four contributes zero independently. For a different prime we have exactly the same two facts. Pair an index free of the prime with its prime multiple whenever that multiple fits. The surviving indices are the ones free of the prime whose partner would lie beyond the endpoint.

Try three as the prime, still stopping at ten. The surviving indices are four, five, seven, eight and ten. Their weights are zero, minus one, minus one, zero and plus one. We arrive at the same minus one by a different window. The general Lean proof first establishes the pairing for additive weights with the required two properties, then proves that Möbius weights satisfy them for every prime.

The successor-window implementation we measured used the prime two. It visited the upper odd window on six fixed inputs. Summing the per-input local instruction counts gave a reduction of 60.28 per cent against the archived factor-list baseline. The general theorem explains which terms a program may skip at any prime. Each implementation and workload needs its own measurement.

> **Display** Cross out the three pairs at ten. Then write $p\nmid k$ and $pk>n$ beside the surviving terms. Local Callgrind readings at 25, 50, 80, 150, 300 and 500 are summarised per input before summation. [Pairing and boundary controls](../theorems/number-theory/PRIME-WINDOW.md) · [Lean specialisation](../theorems/number-theory/second-pass/MertensPrimeWindow.lean#L85-L102) · [odProof receipt](../verification/manifests/mertens-prime-window-4.35.0.json) · [Six-input data](../evidence/measurements/recovered/mertens-fourway.json)

## 8:00–11:00 · What comes with one theorem reference?

For a matrix permanent, each product chooses one entry from every row and uses every column once. Even in a two by two matrix you can see what a zero entry does. If the rows are a, zero and b, c, the two products are a times c and zero times b. A program can skip that second product once it knows the zero is there. Our implementations encode the columns with nonzero entries by setting bits.

Suppose the nonzero columns of a row are one and three, counting from zero. Its mask in binary is one-zero-one-zero. To establish that correspondence in Lean, the proof needs to know which bit is set when we shift a single one into a given position. A one shifted left by three is two cubed. In general, bit j of two to the power n is set exactly when j equals n.

The original proof calls a library theorem with that statement. In the replacement we prove it locally, splitting on the bit below, at or above the exponent. The caller then uses the local theorem in the same rewrite. We can export the implementation by itself. We can also export its correctness theorem, which brings in declarations needed to establish that the implementation computes the specified permanent.

In the L5 comparison the correctness export went from 5,930,707 bytes to 3,586,568. In L6 the saving was also about 2.35 million bytes. Those are reductions of 39.53 and 39.17 per cent. Within each pair, the historical implementation exports matched byte for byte. Following the correctness dependencies explains where to look. Each original correctness export had 240 declaration records under Lean’s Int namespace and 131 under Lean.Omega. Both counts fell to zero in the replacements.

There’s a good control in this experiment. Replacing the helper proof with an axiom compiled and gave a smaller export again. The axiom audit rejected it. If we are going to compare proof sizes, the comparison has to hold the mathematical statement and the permitted proof assumptions fixed.

> **Display** Mark bits one and three, then show the original library reference beside the local call. The number of reachable names, the declaration census and the byte size are distinct quantities. [Exact source change](../evidence/sources/permanent/l5-b/Submission.lean#L31-L55) · [Dependency graph](../figures/rendered/dependency-permanent.svg) · [Exports, checker evidence and adverse controls](../findings/permanent.md)

## 11:00–14:00 · Cheaper replay, larger certificate

The SHA-256 case gives us a choice where the preferred version depends on the question we ask. Each round consumes a constant and a word from the message schedule. The first version builds a list of pairs by zipping the two lists together. Then the round loop takes the pairs apart again. In the second version the loop reads a head from each list and applies the round directly.

For the proof, take any two lists and any starting digest state. If either list is empty, the zip is empty. The ordinary loop returns the state, and so does the direct loop. If both lists have a head, the two implementations apply precisely the same round with those two values. We’re left with two shorter lists at the same new state. That is the induction.

It even tells us what happens when the lists have different lengths. Give the loop two constants and one schedule word. Both versions apply one round and stop there with the resulting state. In the complete program the schedule has its specified length. Proving the helper at the more general input type gives us exactly the induction step we need.

For the measurement, we took one input whose encoded step count is four. In the local Callgrind replay we ran the zipped version, the direct version twice, and the zipped version again. The median instruction count went from about 675 million to 621 million. The decrease was 7.97 per cent. The full correctness export for those same sources grew by 139,717 bytes, or 10.65 per cent.

If replay instructions are the only constraint, the direct traversal wins this comparison. If you’re distributing the smallest of these two certificates, the zipped version wins it. For somebody running an independent checker on a memory budget, I’d want a third measurement, peak memory in that checker. The two figures we have are enough to explain why the choice can go either way.

> **Display** Read the two cases of the round loop below, then show the four-step replay and full correctness-export axes together. [Source of the excerpt and induction](../evidence/sources/sha256/b/Submission.lean#L89-L98) · [Trade-off figure](../figures/sha256-trade-off.svg) · [Input, order and retained observations](../evidence/measurements/sha256-replay.json)

```lean
def roundsK : List Nat → List Nat → Digest → Digest
  | k :: ks, w :: ws, s => roundsK ks ws (round s k w)
  | _, _, s => s
```

## 14:00–18:00 · Which part of the period argument transfers?

I’d like you to try the period argument on a different rule. Take twelve cells in a ring. The entire update is to rotate the row two places to the right. Start with a single mark at site zero. How many ticks before you first get the same row?

Follow the mark. It visits two, four, six, eight, ten and then zero. Six ticks. Now put equal marks at zero, four and eight. Same ring, same update. Take a moment to work out the first return for that row.

After one tick the marks are at two, six and ten. After two they’re at four, eight and zero. That set of sites is where we started. An individual mark has moved four places, and the whole row has already returned. The spatial period of the row is four. We only needed to accumulate a shift of four places.

Here’s the general calculation. Call the smallest positive shift that fixes your row d. Every shift that fixes the row is a multiple of d. To see why, divide that shift by d and look at the remainder. Taking off whole shifts by d preserves the row, so the remainder would also have to fix it. A positive remainder smaller than d would contradict our choice of d.

Now suppose k updates move the row by s places, and the update commutes with rotations. After q blocks the displacement is q times s. Provided the intermediate phases can all be told apart from the starting phase under rotation, every return has to occur at a block boundary. The first suitable block is the smallest positive q for which d divides q times s. Divide d and s by their greatest common divisor. What remains of d must divide q, which gives the first possible q exactly.

For the Rule 110 row at step two, the unique triple zero gives d equal to the ring width. The block is three updates, the displacement is two, and the phase counts do the rest. In the twelve-cell example with three marks, d is four, the block is one tick, and the displacement is two. The same calculation now gives two ticks.

Try dropping the phase test. Put one mark on a three-cell ring and move it one place each tick. Two ticks move it two places, which is a perfectly true displacement statement. Counting only two-tick blocks finds a return at six ticks. The actual first return is three. It occurred between those block boundaries.

That’s the question I’d take from the Workbench to another system. If you find a pattern that comes back shifted, can you identify its spatial symmetry and distinguish its phases? Give me those two facts and we can work out which return is the first.

> **Display** Pause after the three-mark question. The ordinary deduction gives $k d/\gcd(d,|s|)$ under the stated hypotheses. The checked Lean lemma takes the least spatial return as an input. The Python example computes it for a finite word. [Derivation and executable example](../theorems/rule110/RING-WIDTHS.md#rows-with-spatial-symmetry) · [Generic Lean theorem](../theorems/rule110/second-pass/DisplacementPeriod.lean#L53-L68) · [Generic odProof receipt](../verification/manifests/rule110-second-pass-4.35.0.json)
