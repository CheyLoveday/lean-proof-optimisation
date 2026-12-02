# What can we prove we don’t need to compute?

Six 90-second talks from Chey Loveday’s Lean Kernel Workbench. Read the ordinary paragraphs aloud. The display notes and source links are for the speaker. For a longer slot, use the [six-minute introduction](six-minutes.md) or the [eighteen-minute research talk](eighteen-minutes.md).

## 1. Where does 384 come from?

Take a ring of 256 cells. Write one-one-one-zero all the way round it, then flip the first one to zero. Run Rule 110, which updates every cell from itself and its two neighbours. Two updates in, the row enters a cycle. Its first return takes another 384 updates. Where does that number come from?

Look at the row at step two, then at step five. It’s the same row, two places further round the ring. That motion repeats every three updates. It takes 128 such moves to go round once. Three times 128 gives 384.

There’s still an earlier return to rule out. Count adjacent pairs of zeros. The three phases have two, three and one, so we can tell them apart. In the first phase there’s exactly one run of three zeros. That mark has to come all the way round.

We proved this in Lean for every width divisible by four from twelve upwards. The first return takes one and a half times the width.

> **On screen** Follow the marker from site one at step two to site three at step five. For the specified seed at width $4m$, $m\ge3$, the exact preperiod is 2 and the least period is $6m$. The figure depicts width 256. [Orbit figure](../figures/rendered/rule110-travelling-orbit.svg) · [Proof, exceptions and prior glider work](../theorems/rule110/RING-WIDTHS.md) · [Lean declaration](../theorems/rule110/all-widths/Rule110AllWidths.lean#L153-L171) · [odProof receipt](../verification/manifests/rule110-all-widths-4.35.0.json)

## 2. Which terms can we cross out?

Suppose I want the Mertens sum up to ten. Each integer gets a Möbius weight. One gets plus one. A prime gets minus one. Two distinct primes multiplied together give plus one. Anything divisible by a prime square gets zero.

Now pair one with two, three with six, and five with ten. In each pair the weights cancel. Four and eight already have weight zero. That leaves seven and nine. Seven contributes minus one and nine contributes zero. There’s the answer, minus one.

The useful part is knowing which terms to visit in the first place. For any prime, pair each index free of that prime with its prime multiple whenever the multiple still fits in the sum. Lean verifies the resulting identity for every prime. At two, we only need the odd indices above the halfway point.

Our successor-window implementation used about sixty per cent fewer instructions than the factor-list baseline in total across six local replay inputs. If you try the pairing yourself, remember the pair ending at ten counts.

> **On screen** The surviving indices satisfy $1\le k\le n$, $p\nmid k$ and $pk>n$. For the $p=2$ successor-window candidate, the six-input reduction in summed local Callgrind instruction references was **60.28%**. [Worked identity](../theorems/number-theory/PRIME-WINDOW.md) · [Lean specialisation](../theorems/number-theory/second-pass/MertensPrimeWindow.lean#L85-L102) · [odProof receipt](../verification/manifests/mertens-prime-window-4.35.0.json) · [Measured cohort](../evidence/measurements/recovered/mertens-fourway.json)

## 3. How much can one lemma add to a proof?

Eight in binary is one-zero-zero-zero. Count from the right, starting at zero, and just bit three is set. The same fact works for any exponent. In two to the power n, bit j is set exactly when j equals n.

We used that fact in two programs for the permanent of a matrix. A bit marks a column containing a nonzero entry. One part of the correctness proof has to show that the marks agree with the entries in the row.

We changed which proof of the bit fact Lean used. The local proof deals with three cases. The bit we’re testing is below the exponent, at it, or above it. That changes which earlier results the exported proof depends on.

In both versions, the correctness certificate got about thirty-nine per cent smaller. The recorded implementation exports matched byte for byte within each comparison. If you have a large certificate, pick a theorem it depends on and follow what that one reference brings in.

> **On screen** L5 went from 5,930,707 to 3,586,568 bytes, down **39.53%**. L6 went from 5,994,409 to 3,646,587 bytes, down **39.17%**. [Local proof and call site](../evidence/sources/permanent/l5-b/Submission.lean#L31-L55) · [Dependency graph](../figures/rendered/dependency-permanent.svg) · [Export comparison and paired identity evidence](../findings/permanent.md#what-the-exports-show)

## 4. How many rows could have come before this one?

Give me a ring with one cell and tell me its value after a Rule 110 update is zero. What was there before? Either bit works. On that ring, the cell is its own left and right neighbour. Three zeros produce zero. Three ones also produce zero. So the answer is two.

For a longer row I draw four points, one for each pair of bits. An edge from a-b to b-c records their overlap. Give that edge the output that Rule 110 assigns to a-b-c. Now read the desired output row around the ring, following edges with those labels.

The last pair has to match the first. With a fixed starting site, each closed path reconstructs one whole predecessor row. Every predecessor gives us a path back. That’s why counting the paths gives the exact answer at every positive width.

Try it with a different rule. If each site reports its own bit XOR the bit to its right, what condition lets you close the path?

> **On screen** Mark the cut on the ring. The natural-number trace of the ordered product of four-state transfer matrices counts closed paths with multiplicity. [Labelled graph](../figures/rendered/rule110-predecessor.svg) · [Counting proof](../theorems/rule110/README.md#labelled-paths-and-weighted-predecessor-counts) · [Lean trace identity](../evidence/theorem-sources/rule110/global-dynamics/Rule110TraceFibre.lean#L542-L552) · [Cyclic XOR exercise and answer](../methodology/ANSWERS.md#cyclic-xor-labels)

## 5. Why ask Lean to search for a branch we already know?

In our prime-counting sieve, we group candidate divisors into blocks of thirty and combine their strike sets. The proof has to show that a strike in one of eight sets belongs to their union. We already know which set we’re in.

The offsets run from seven to thirty-six. Take thirty-one. Its set is the rightmost branch. We’ve got a proof that our element belongs to that set, so we can hand it straight to Lean’s right-hand constructor. At twenty-nine we go left once, then right. The position tells us how to write the proof.

The original version asked a tactic to search in each branch. We replaced that call with the explicit constructors. Across four baseline compiles and two with the change, the median time to compile the whole file fell from about 3.18 seconds to 1.77.

That’s a place I’d look in another proof. If you can point to the branch the tactic is going to find, try writing down the witness and timing the compile.

> **On screen** The recorded whole-file wall median fell **44.26%** and the median tactic execution time fell **65.71%**. Ordinary baseline wall times ranged from 3.081 to 4.140 seconds. The measurement is compilation on Lean 4.33.1. [Constructors for residues 31 and 29](../evidence/sources/primecount/b/Submission.lean#L550-L560) · [Matched scope and run order](../findings/primecount.md#what-the-repeat-shows) · [Timing receipt](../evidence/measurements/primecount-v7.json)

## 6. We removed a list. Which part got cheaper?

In our SHA-256 implementation, each round needs a constant and a word from the message schedule. The first version zips the two lists into a list of pairs. The next loop opens up each pair and does the round. What happens if we take one item straight from each list?

The proof follows the code. When either list runs out, both versions return the current state. When both have a first item, both apply the same round. We’re left with the two shorter lists and the same new state. That proves the equality for arbitrary lists, including lists of different lengths.

We then replayed one target with four digest steps. The median local instruction count fell by just under eight per cent. We also exported the full correctness proof for those same sources. That file grew by more than ten per cent.

If you had to choose between the two versions, which would you take? I’d want to know whether replay instructions or certificate size were the constraint.

> **On screen** Four-step median local Callgrind instruction references **−7.97%**. Full correctness-export bytes **+10.65%**. [Direct loop and induction](../evidence/sources/sha256/b/Submission.lean#L89-L98) · [Two-objective figure](../figures/sha256-trade-off.svg) · [Replay observations and export identities](../evidence/measurements/sha256-replay.json)
