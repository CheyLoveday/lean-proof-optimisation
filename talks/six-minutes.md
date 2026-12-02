# Six minutes on a travelling bit and a smaller proof

Chey Loveday · Lean Proof Optimisation. Read the ordinary paragraphs aloud. Timings include a short pause at each display. [Six short talks](README.md) · [Eighteen-minute research talk](eighteen-minutes.md)

## 0:00–2:40 · Why 384?

I want to start with a calculation you can do on a piece of paper. Take 256 cells and join the ends to make a ring. Write one-one-one-zero repeatedly. At the first position, change the one to a zero. Now apply Rule 110. Each cell reads itself and its two neighbours, and all the cells update together. When will we see a row we’ve seen before?

Pick out the row at step two. At step five we have exactly the same row shifted two places to the right. The update works the same way at every site, so rotating a row and updating it gives the same answer as updating it and rotating the result. We can use that equality again. At step eight the row has moved another two places. Three updates buy us a shift of two, however far round we’ve got.

One lap takes 128 such shifts. Multiply by three and we get 384 updates. We have proved a return. To call it the first return, we have to account for everything that could happen before it.

Count the places where two zeros start side by side, including across the join. The successive phases have two, three and one. A rotation carries those counts with it, so the first phase can only return after a whole number of three-step blocks. In that phase just one site starts a run of three zeros. Until the mark comes back to its site, the row is different. At step one, every zero is isolated. That also tells us why the cycle starts at step two.

The first repeat on our ring is at step 386, when we see step two again. Lean proves the same exact entry time and period formula for every width divisible by four from twelve upwards. If there are four times m cells, the period is six times m. The small rings have their own answers.

> **Display** Point to the rows at steps two and five, then to the three phase counts. The Lean proof uses the displacement, exclusion of other phases and least spatial return in one application. [Orbit figure](../figures/rendered/rule110-travelling-orbit.svg) · [Proof and small rings](../theorems/rule110/RING-WIDTHS.md) · [Source of the excerpt](../theorems/rule110/all-widths/Rule110AllWidths.lean#L168-L172) · [Verified declaration](../verification/manifests/rule110-all-widths-4.35.0.json)

```lean
  have hleast := leastReturn_of_displacement update (shift 2) (phase N 2) 3 (2 * m)
    (by decide) (update_shift 2) (displacement hN h4)
    (exclude_other_phases hN h4) (spatial_return m hm)
```

## 2:40–5:00 · What did one bit lemma bring into the certificate?

In the permanent work the bit has a different job. The permanent of a matrix adds up products, choosing one entry from each row and using every column exactly once. If an entry is zero, every product using it is zero. Our code keeps track of the columns with nonzero entries by marking their positions in a number.

Take column three. Shifting a one left three places gives eight. Look at eight in binary and just bit three is set. The correctness proof needs that little fact at an arbitrary column. Lean already has a theorem about testing a bit of a power of two. We used it in the original proof.

We replaced that reference with a local proof of the same statement. It considers the tested bit below the exponent, at the exponent and above it. Each case follows from elementary facts about bits. To see the consequence, we exported the theorem asserting that the program computes the permanent, together with the earlier declarations that theorem uses.

In the first version the export went from about 5.93 million bytes to 3.59 million. In the second it went from about 5.99 million to 3.65 million. That’s roughly thirty-nine per cent in each case. The historical records also give us a control. Within each comparison, the separate export of the implementation matched byte for byte.

I’d start an investigation like this with the theorem somebody will actually check. Follow its dependencies, change one proof, and export from the same theorem again. That’s how we found out what the substitution really removed.

> **Display** Mark the theorem reference in the original mask proof, then the local replacement below. Show the two correctness-export pairs in bytes. The paired reductions are **39.53%** and **39.17%**. [Original proof](../evidence/sources/permanent/l5-a/Submission.lean#L32-L41) · [Source of the excerpt](../evidence/sources/permanent/l5-b/Submission.lean#L49-L55) · [Dependency figure](../figures/rendered/dependency-permanent.svg) · [Export measurements](../findings/permanent.md#what-the-exports-show)

```lean
    simp only [maskOf, Nat.testBit_or, testBit_maskOf ps j,
      Nat.one_shiftLeft, testBit_two_pow', Bool.or_eq_true]
```

## 5:00–6:00 · What would it take to claim faster checking?

Suppose I hand you those smaller files and ask how much faster the checker will finish. What would you measure?

I’d run the same checker on each export, record its elapsed time and peak memory, and repeat the comparison under the same conditions. That would answer a new question. The figure we have measures the bytes needed to export correctness for those two programs.

In the Workbench you can inspect both arguments. In the ring proof, look for the line that rules out an earlier return. In the permanent proof, follow the replacement lemma to its caller and compare the exported files. Those are two places where you can see exactly what changing a proof buys you.

> **Speaker note** Checker time and peak memory here describe a proposed measurement. The historical record identifies checker outcomes and certificate sizes. [Verification scope](../findings/permanent.md#verification) · [Worked strategy](../methodology/STRATEGIES.md#construct-the-witness-and-inspect-its-dependencies)
