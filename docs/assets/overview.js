import { mount as mountPredecessor, nextRow, returnCounts } from './predecessor-game.js';
import { mount as mountCancellation } from './cancellation-game.js';
import { mount as mountTradeoff } from './pareto-game.js';

const root = document.getElementById('lkwo-research');
const skip = document.getElementById('lkwo-skip');
const loading = document.getElementById('lkwo-load');

async function loadOverview() {
  loading.hidden = false;
  loading.textContent = 'Loading the interactive data…';
  const response = await fetch(new URL('../data/interactive.json', import.meta.url));
  if (!response.ok) throw new Error('The data file returned HTTP ' + response.status);
  const records = await response.json();
  if (records.schema !== 'lean-proof-optimisation-interactive-v1') {
    throw new Error('Unsupported data format');
  }
  startOverview(records);
  loading.hidden = true;
}

function startOverview(records) {
  const node = name => root.querySelector('#lkwo-' + name);
  const edition = 'https://github.com/CheyLoveday/lean-proof-optimisation/blob/0a8f30ba3db67eb38b88eccb1f3433694f17767f/';
  const widths = [4, 8, 12, 16, 24, 64, 256];
  const routes = new Map([
    ['orbit', 'orbit'], ['theorems', 'strategies'], ['measurements', 'results'],
    ['discoveries', 'sweeps'], ['explorer', 'explorer'], ['pareto', 'pareto'], ['games', 'games']
  ]);
  const tabs = [...routes.values()];
  const tablist = root.querySelector('[role="tablist"]');
  const openingDesign = 'a8bcf6f2a2631f7d';
  const state = {
    tab: 'orbit', width: 12, step: 2, study: 'sha', family: 'rule110', target: '000', depth: 3,
    blockWidth: 'all', sweepExample: 'widening', sweepPair: 'matched', gridId: openingDesign,
    cohort: 'wide', objectives: 'all', paretoId: openingDesign, frontierOnly: false
  };
  const targets = ['000', '111', '0', '01010', ''];
  const cases = 'case-studies/';
  const evidence = 'evidence/measurements/';

  const publicEdition = 'https://github.com/CheyLoveday/lean-proof-optimisation/blob/main/';
  const sweepGuide = 'docs/INTERACTIVE-EVIDENCE.md';
  const dataLink = './data/interactive.json';

  const middle = values => [...values].sort((a, b) => a - b)[1];
  const fieldNames = records.fields;
  const gridRows = records.grid.map((values, index) => {
    const config = Object.fromEntries(fieldNames.map((field, i) => [field, values[i]]));
    const id = values[fieldNames.length];
    const measurement = records.timings[id];
    const timing = measurement && {
      round: measurement.round,
      cases: measurement.cases.map(c => [c.input, middle(c.wall_ns), Math.max(...c.peak_rss_kib)])
    };
    return {
      id, config, sourceHash: values[fieldNames.length + 1], line: index + 1, timing,
      costs: timing ? [timing.cases.reduce((sum, c) => sum + c[1], 0), Math.max(...timing.cases.map(c => c[2]))] : null
    };
  });
  const gridById = new Map(gridRows.map(row => [row.id, row]));
  const configKey = config => fieldNames.map(field => config[field]).join('|');
  const gridByConfig = new Map(gridRows.map(row => [configKey(row.config), row]));
  const timedGrid = gridRows.filter(row => row.timing);
  const gridOptions = {
    width: { label: 'Cells per block', values: {8:'8 cells',16:'16 cells',32:'32 cells',64:'64 cells',128:'128 cells',256:'256 cells'} },
    gather: { label: 'How to gather the bits', values: {butterfly:'Masks and shifts',multiply:'Multiplication',scalar:'One bit at a time'} },
    lane_bits: { label: 'Spacing between packed values', values: {64:'64 bits',128:'128 bits'} },
    packing: { label: 'Form the next packed input', values: {direct:'Rebuild from scratch',recurrence:'Use the preceding block'} },
    constants: { label: 'Constants', values: {structural:'Build an expression',literal:'Use a numeric literal'} },
    assembly: { label: 'Assemble blocks', values: {shift_or:'Shift and combine with OR',horner:'Horner accumulation'} },
    transition: { label: 'Apply the update', values: {negative:'Negative Boolean formula',positive:'Positive Boolean formula',positive_masked:'Positive formula with final mask'} },
    state: { label: 'Store the ring', values: {dense:'Contiguous bits',sparse:'Spaced bits'} }
  };
  const gathersAt = new Map(Object.keys(gridOptions.width.values).map(w => [
    Number(w), new Set(gridRows.filter(row => row.config.width === Number(w)).map(row => row.config.gather))
  ]));
  const sweepWidths = [...gathersAt].map(([cells, gathers]) => ({
    cells, gathers: gathers.size, timed: timedGrid.filter(row => row.config.width === cells).length
  }));
  const milliseconds = nanoseconds => (nanoseconds / 1000000).toFixed(3);
  const wideTimings = [64, 128].flatMap(lane => ['direct', 'recurrence'].map(packing => {
    const pair = [128, 256].map(width => gridByConfig.get(configKey({
      width, gather:'butterfly', lane_bits:lane, packing, constants:'literal', assembly:'shift_or', transition:'negative', state:'dense'
    })).costs[0]);
    return [lane + ' bits · ' + (packing === 'direct' ? 'rebuild' : 'reuse'), ...pair];
  }));
  const mixedWidthComparison = {
    caption: 'Local Lean replay, summed over three input medians. Both programs form each new input from the preceding block.',
    columns: ['Cells per block', 'Bit spacing', 'Time (ms)'],
    rows: [['128', '64 bits', milliseconds(wideTimings[1][1])], ['256', '128 bits', milliseconds(wideTimings[3][2])]],
    observation: 'Here the 128-cell total was about seven microseconds lower. Changing the spacing along with the width reverses the observed order. This pair alone cannot isolate the effect of width.'
  };
  const factorialTotals = records.discoveries.factorial.totals_ns;
  const sweepExamples = {
    widening: {
      question: 'The ring always had 256 cells. The quickest of our first 32 programs packed 64 cells per block and wrote its constants as numbers. We kept that way of writing constants and tried eight wider designs. Each built its next block’s input from scratch or from the preceding block.',
      caption: 'Local Lean replay time in milliseconds. Each value sums the median time for three inputs.',
      columns: ['Spacing and packing', '128 cells', '256 cells'],
      rows: wideTimings.map(([label, narrow, wide]) => [label, milliseconds(narrow), milliseconds(wide)]),
      observation: 'Moving from 128 to 256 cells took less time in all four matched pairs. The quickest of the eight built each new input from the preceding block, with packed values starting 64 bits apart.',
      next: 'What we tried next',
      meaning: 'We kept the 256-cell blocks and 64-bit spacing and changed how Lean expressed the bit operations. Calling the underlying natural-number operations directly took less time on all three inputs with both packing methods. Those six comparisons establish a local result for the tested programs.',
      routes: [['Initial and widening rounds', sweepGuide + '#local-lean-replay', publicEdition], ['Follow-up operator test', sweepGuide + '#follow-up-experiments', publicEdition], ['Sweep and samples (JSON)', dataLink, '']]
    },
    blocks: {
      question: 'Does it cost less to copy neighbouring cells once and use them for several updates? The Apple screen compared several ways to group the work. Each program had its own matched run of the same reference implementation.',
      caption: 'Change in Apple instruction counts, summed over six input medians',
      columns: ['Implementation', 'Change from its reference'],
      rows: [['Copy of the reference', '0.11% more'], ['Copy neighbours (halo2)', '1.64% fewer'], ['Handle early updates separately (peel2)', '22.09% more']],
      observation: 'The two ways of grouping updates moved costs in opposite directions. The halo result warranted a second measurement on another platform.',
      next: 'What happened on Linux?',
      meaning: 'In two six-input repeats, halo2 used 5,190 and 6,975 fewer Callgrind instructions than its matched reference. Both two-update inputs individually cost more in each repeat. Looking at the inputs separately exposed where grouping helped.',
      routes: [['Apple samples', evidence + 'recovered/r110-052-search-blocks.json'], ['Linux repeats and scope', sweepGuide + '#follow-up-experiments', publicEdition], ['Linux counts (JSON)', dataLink, '']]
    },
    combined: {
      question: 'We changed how the program built the starting row. One change precomputed a packed constant. The other hoisted repeated shift work. Trying all four combinations let us ask whether using both saved more than their individual effects predicted.',
      caption: 'Four programs interleaved in one session. Sum of six input medians in milliseconds.',
      columns: ['Change to the starting row', 'Local Lean replay (ms)'],
      rows: [
        ['Neither change', milliseconds(factorialTotals['00'])],
        ['Hoist repeated shift work', milliseconds(factorialTotals['10'])],
        ['Precompute the packed constant', milliseconds(factorialTotals['01'])],
        ['Use both changes', milliseconds(factorialTotals['11'])]
      ],
      observation: 'The combined program had the lowest displayed total. A separate matched test of precomputing the constant alone saved 5.60% in summed median wall time.',
      next: 'Did the changes reinforce each other?',
      meaning: 'We timed identical code under four labels to measure variation. On zero of six inputs did extra savings from combining the changes clear that control. The combined program stayed the local choice, with no evidence here for an extra benefit from interaction.',
      routes: [['Four-way design and negative control', sweepGuide + '#follow-up-experiments', publicEdition], ['Factorial measurements (JSON)', dataLink, '']]
    },
    orbit: {
      question: 'On a ring filled with copies of 1110, flip the first 1 to 0. Keep that starting pattern and the Rule 110 update fixed. Vary the ring width and watch for the first exact repeat of a whole row.',
      caption: 'Six examples from the 22 ring widths checked. All times are numbers of updates.',
      columns: ['Cells', 'Cycle starts', 'Steps per cycle'],
      rows: [['4', '1', '2'], ['8', '0', '16'], ['12', '2', '18'], ['16', '2', '24'], ['20', '2', '30'], ['256', '2', '384']],
      observation: 'At 12, 16 and 20 cells the periods are 18, 24 and 30. The same ratio held at every sampled width of at least 12. Four and eight cells gave genuine exceptions.',
      next: 'What turns the pattern into a theorem?',
      meaning: 'For widths divisible by four from 12 upwards, the step-two row has a unique run of three zeros. The row shifts two places every three updates, and the intervening phases cannot match it. That argument proves the first return. For every width 4m with m ≥ 3, Lean verifies cycle entry at step 2 and minimal period 6m.',
      routes: [['22 finite checks', 'evidence/verification/second-pass/rule110-ring-widths.json'], ['Proof and exceptions', 'theorems/rule110/RING-WIDTHS.md'], ['Lean verification', 'verification/manifests/rule110-all-widths-4.35.0.json']]
    },
    affine: {
      question: 'Can we predict the centre cell two Rule 110 updates later by adding a constant and one weight for each input bit that is 1, then reading a single digit of that sum? We varied the weights and the digit, then repeated the search on just the five-cell windows that can actually occur after one update.',
      caption: 'Number of working coefficient choices in the finite searches',
      columns: ['Binary digit read', 'All 32 windows', '31 reachable windows'],
      rows: [['4s digit', '0', '0'], ['8s digit', '0', '0'], ['16s digit', '0', '0']],
      observation: 'A one-update control found eight working choices. For two updates, restricting the inputs to reachable windows still produced none at any of the three tested digits.',
      next: 'Why must the 4s digit fail?',
      meaning: 'In three groups of reachable windows the true output is 1 on 9, 9 and 10 inputs. For this kind of weighted sum the first two odd counts force the third to be odd too. The written proof gives the contradiction. Lean verifies it under a parity law whose general arithmetic proof in Lean remains open.',
      routes: [['Public finite search', 'evidence/verification/arithmetic/image_obstruction_checks.json'], ['Parity argument and Lean scope', 'theorems/arithmetic/README.md#affine-extraction-and-the-reachable-image']]
    },
    mertens: {
      question: 'In the Mertens sum, an odd index and its double cancel when both lie within the sum. Could another multiplier p do the same? The proposed rule keeps indices k up to the endpoint n when p does not divide k and p times k exceeds n.',
      caption: 'Fix the endpoint at 4 and change only the multiplier',
      columns: ['Multiplier', 'Full sum', 'Proposed shorter sum'],
      rows: [['2 (prime)', '−1', '−1'], ['3 (prime)', '−1', '−1'], ['4 (composite)', '−1', '−2']],
      observation: 'Ten primes gave agreement at every endpoint from 0 to 240. The composite multiplier 4 fails already at endpoint 4. The term at 4 has weight zero, so it cannot cancel the term at 1.',
      next: 'Which hypotheses make cancellation work?',
      meaning: 'A paired index needs a partner of opposite weight, and multiples of the squared multiplier must have weight zero. Möbius weights satisfy both rules for every prime. The Lean proof covers all primes and endpoints. The measured instruction saving belongs to the original multiplier-two program.',
      routes: [['Finite controls and counterexamples', 'evidence/verification/second-pass/mertens-prime-window.json'], ['Pairing argument', 'theorems/number-theory/PRIME-WINDOW.md'], ['Lean verification', 'verification/manifests/mertens-prime-window-4.35.0.json']]
    }
  };

  const studies = {
    sha: {
      arms: 'Read two lists together and skip the temporary list',
      scope: 'Both programs computed the same hash. Callgrind counted instructions while replaying one four-step input. Each version ran twice, in the order original, changed, changed, original.',
      values: [
        ['Instructions during replay (median)', 674876859.5, 621102310, 'Ir'],
        ['Size of the exported correctness proof', 1312310, 1452027, 'B']
      ],
      boundary: 'The computation took fewer instructions. The file containing its proof and the declarations that proof uses grew by 139,717 bytes.',
      detail: 'findings/sha256.md', receipt: evidence + 'sha256-replay.json'
    },
    lemma: {
      arms: 'Prove the same bit fact with fewer dependencies',
      scope: 'Two versions of the Permanent algorithm, L5 and L6, each replaced the same library lemma with a local proof. Each percentage compares one version before and after that change.',
      values: [
        ['L5 exported proof size', 5930707, 3586568, 'B'],
        ['L6 exported proof size', 5994409, 3646587, 'B']
      ],
      boundary: 'Each proof file lost 240 records from Int and 131 from Lean.Omega. The original and changed exports of the executable definition matched byte for byte in each pair.',
      detail: 'findings/permanent.md', receipt: 'evidence/verification/permanent.json'
    },
    prime: {
      arms: 'Tell Lean which branch proves the claim',
      scope: 'Lean originally searched for a proof. The new version supplies the known branch directly. Six profiled compiler runs on Lean 4.33.1 give the medians below, four for the original and two for the change.',
      values: [
        ['Elapsed time to elaborate the whole file', 3.182012894, 1.773757982, 's'],
        ['Time spent running proof-building tactics', 2.215, 0.7595, 's']
      ],
      boundary: 'Elaboration turns the source into definitions and proof terms. Original whole-file times ranged from 3.081 to 4.140 seconds. The two timing measures overlap.',
      detail: 'findings/primecount.md', receipt: evidence + 'primecount-v7.json'
    },
    mertens: {
      arms: 'Cancel pairs before computing the Mertens sum',
      scope: 'The original factored each term. The new version updated a moving sum over the upper odd indices. Callgrind counted replay instructions on six inputs, 25, 50, 80, 150, 300 and 500.',
      values: [['Instructions counted across the six inputs', 6986856160, 2774904278, 'Ir']],
      boundary: 'The cancellation holds for every endpoint. The instruction saving was measured for this implementation across these six inputs.',
      detail: cases + 'mertens/README.md', receipt: evidence + 'recovered/mertens-fourway.json'
    },
    support: {
      arms: 'Skip zero entries when searching matrix rows',
      scope: 'The original scanned the whole row. The new search considered only nonzero entries. Each version ran once on each of the same 15 local inputs.',
      values: [
        ['Elapsed time summed over all 15 cases', 115662579764, 32692943039, 'ns'],
        ['Largest per-case peak in resident memory', 8181352, 2382944, 'KiB']
      ],
      boundary: 'Time adds across the cases. Memory is the largest amount held in RAM in any one case during replay.',
      detail: cases + 'permanent/README.md', receipt: evidence + 'recovered/permanent-threeway.json'
    },
    halo: {
      arms: 'Group four Rule 110 updates into one block',
      scope: 'Two hosted practice records label the versions 046 and Halo4. Each total adds the displayed median instruction counts on the two-, four- and eight-update inputs.',
      values: [['Sum of instruction medians', 2816358, 1756219, 'instructions']],
      boundary: 'The practice record identifies Halo4 by name. It omits the uploaded file’s fingerprint and the evaluator specification, which limits reconstruction of the run.',
      detail: cases + 'rule110/README.md#hosted-public-practice', receipt: evidence + 'recovered/r110-practice.json'
    }
  };

  const strategies = {
    rule110: {
      title: 'Which rows could have produced this one?',
      example: 'A predecessor is an earlier row that gives the chosen row in one update. Try 000, then 111. The sites are numbered, so rotations can count as different rows.',
      move: 'Remember the last two bits. Try a new bit only when that triple produces the required output. At the end of the ring, the last pair must match the pair you started with.',
      limit: 'Closing the loop matters. Counting walks that end at a different pair would admit rows that fail where the ends meet.',
      exact: 'On every positive-width indexed ring, each predecessor corresponds to exactly one closed walk reading the output in order. The trace is the sum of the four counts of walks that end at their own starting pair.',
      support: 'The historical Lean source proves the correspondence and the counting identity. The example checks both counts for the selected row. Width zero has one empty predecessor and a trace of four.',
      guide: 'theorems/rule110/README.md#labelled-paths-and-weighted-predecessor-counts',
      source: 'evidence/theorem-sources/rule110/global-dynamics/Rule110TraceFibre.lean'
    },
    cone: {
      title: 'Which starting cells can affect site zero?',
      example: 'After three updates on an infinite row, the answer at site zero can depend on the cell three places to its right. Two places are enough on its left.',
      move: 'To prove a boundary is exact, find two starting rows that differ only at that boundary and give different answers at the chosen site.',
      limit: 'The left and right examples can use different starting rows. On a small ring two numbered positions can refer to the same cell.',
      exact: 'After t updates on the infinite line, the required interval runs from i − ⌈2t/3⌉ to i + t for output site i. The brackets round up to a whole cell. For t > 0 each endpoint can matter. At t = 0 only site i is needed.',
      support: 'Historical Lean declarations prove sufficiency and provide witnesses for sharpness. The slider displays the interval in that theorem.',
      guide: 'theorems/rule110/README.md#sharp-causal-cone',
      source: 'evidence/theorem-sources/rule110/global-dynamics/Rule110ConeSharpness.lean'
    },
    symmetry: {
      title: 'Why can the same rotation return sooner?',
      example: 'Rotate a twelve-cell ring two places per tick. One mark takes six ticks to get home. With three identical marks four places apart, two ticks bring the entire row back to its starting arrangement.',
      move: 'Find the smallest shift that already leaves the row unchanged. Count how many moves of the proposed size reach a multiple of that shift.',
      limit: 'If a move represents several updates, an earlier phase might already be a rotation of the starting row. Rule that out before calling the return the first one.',
      exact: 'Assume the update commutes with rotations on a positive-width ring. Suppose k > 0 updates shift the row s places and none of the intermediate phases is a rotation of that row. If d is its least positive spatial period, the least return takes k × d / gcd(d, |s|) updates. Here gcd is the greatest common divisor.',
      support: 'The cyclic-shift formula has a written proof. Lean checks the general displacement inference and, separately, the all-width Rule 110 result. The two twelve-cell examples use pure rotation, with k = 1.',
      guide: 'theorems/rule110/RING-WIDTHS.md#rows-with-spatial-symmetry',
      source: 'theorems/rule110/second-pass/DisplacementPeriod.lean', sourceLabel: 'Generic Lean theorem'
    },
    affine: {
      title: 'Can one binary digit compute two updates?',
      example: 'Take five neighbouring cells that can occur after one Rule 110 update. Could we predict their centre after two more updates by adding a fixed weight for each 1 to a constant, then reading the binary digit worth four? The answer is no for this class of shortcuts.',
      move: 'Test what any choice of weights would force. In three groups of 16 reachable windows, the true answer is 1 on 9, 9 and 10 inputs. The first two odd counts force every weight to be odd. Those weights would force the third count to be odd too.',
      limit: 'This rules out one weighted sum followed by reading its 4s digit. A different digit or a different kind of circuit is a different mathematical question.',
      exact: 'Write the inputs a, b, c, d, e. Vary four bits at a time, fixing e = 1, a = 1 and b = 0 respectively. For bit 2 of a constant plus an integer-weighted sum, the parity of each group is the product of the four varied weight parities. The actual parities are odd, odd, even.',
      support: 'The finite truth table gives the counts 9, 9 and 10. Lean checks which windows are reachable, verifies the parities odd, odd, even, and proves the contradiction under the weight-parity law. The written proof derives that law for integer weights. Formalising the law and connecting it to the Lean assumption remain open.',
      guide: 'theorems/arithmetic/README.md#affine-extraction-and-the-reachable-image',
      source: 'evidence/theorem-sources/arithmetic/kernel/ImageObstruction.lean', sourceLabel: 'Conditional Lean theorem'
    },
    mertens: {
      title: 'Which terms can disappear before we add?',
      example: 'The Mertens sum adds weights that are −1, 0 or 1. Up to ten, pair 1 with 2, 3 with 6 and 5 with 10. Each pair adds to zero. Of the odd indices left, 7 contributes −1 and 9 contributes zero.',
      move: 'Match each eligible index with a different partner of opposite weight. Multiples of four already have weight zero, so only odd indices above half the endpoint remain.',
      limit: 'Both partners must be in the sum. At ten, 5 and 10 cancel exactly at the endpoint. The next odd index, 7, has its partner outside.',
      exact: 'For any prime p and natural endpoint n, sum only the positive indices k ≤ n for which p does not divide k and p × k > n. This gives the full Mertens sum. At n = 0 the sum is empty.',
      support: 'The arbitrary-prime identity passed the recorded Lean and odProof checks. The separate instruction saving was measured for p = 2 on six inputs.',
      guide: 'theorems/number-theory/PRIME-WINDOW.md',
      source: 'verification/manifests/mertens-prime-window-4.35.0.json', sourceLabel: 'odProof check'
    },
    arithmetic: {
      title: 'When can we keep using a different representation?',
      example: 'Store a number as ten times its value. Starting at 3, two increments give 5. In storage the same journey is 30, 40, 50. Divide by ten once at the end.',
      move: 'Show that one update agrees in both representations, that it keeps the state in the allowed set, and that the final stored value gives the answer you need.',
      limit: 'If two different states share a code, that code cannot recover both originals. It can still recover an answer they have in common.',
      exact: 'If encoding after a step equals stepping after encoding on an invariant set, induction gives the same equality after every natural number of steps. A final quantity can be recovered if it is determined by the code on that set.',
      support: 'The historical Lean transport and readout declarations have empty transitive axiom lists. The multiples-of-ten example illustrates the theorem.',
      guide: 'theorems/arithmetic/README.md#invariant-transport-and-lossless-readout',
      source: 'evidence/theorem-sources/arithmetic/kernel/Transport.lean'
    },
    permanent: {
      title: 'When can a whole branch of a search be skipped?',
      example: 'A term of a matrix permanent picks one entry from each row and uses each column once. If a remaining row has a nonzero entry only in a column already used, every completion contributes zero.',
      move: 'Keep the blocked row as the reason to stop. Using more columns can only leave it blocked.',
      limit: 'Two rows may each have one free choice but need the very same column. Passing the single-row check gives no guarantee they can both be filled.',
      exact: 'If all nonzero columns of a remaining row are already used, the recursive sum for that suffix is zero. This is a sufficient condition for pruning.',
      support: 'The historical Lean source proves persistence of the blocked row and the zero contribution. The uniform-support timing comparison measures a distinct optimisation.',
      guide: cases + 'permanent/README.md#two-ways-to-reduce-the-search',
      source: 'evidence/theorem-sources/families/permanent/l4/Submission.lean'
    },
    primecount: {
      title: 'Why make Lean search when the branch is known?',
      example: 'The sieve groups eight sets of multiples together. Once the proof knows that the divisor offset is 31, it already knows which set contains the member. It can give Lean that branch directly.',
      move: 'A witness is the evidence that selects a branch. Construct it from the position already identified by the arithmetic.',
      limit: 'The offsets run from 7 through 36. In that window 31 represents remainder 1 on division by 30.',
      exact: 'For every pair of natural numbers n, q and offset 7 ≤ r < 37 indivisible by 2, 3 and 5, the set struck by 30q + r is contained in the union for that block.',
      support: 'The two Lean sources prove the same inclusion. A separate six-call timing comparison covers construction of the proof for this file.',
      guide: 'findings/primecount.md',
      source: 'evidence/sources/primecount/b/Submission.lean'
    },
    partition: {
      title: 'How do we count each way of making four just once?',
      example: 'Using parts at most 3, the partitions of 4 are 1+1+1+1, 2+1+1, 2+2 and 3+1. Only the last contains a 3. Remove its 3 and what remains is the unique partition of 1.',
      move: 'Split the count by whether the largest allowed part occurs. In the second group, removing one copy can always be undone by putting it back.',
      limit: 'If the target is smaller than the proposed part, the second count is zero. Natural-number subtraction alone would give index zero, which already has one empty partition.',
      exact: 'When k + 1 ≤ n, the number of partitions of n with parts at most k + 1 is the count with parts at most k plus the count for n − k − 1 with parts at most k + 1. Below that boundary, only the first count contributes.',
      support: 'The guarded recurrence and the row-by-row implementation have historical Lean proofs. The packed-coefficient proposal has separate assumptions and evidence.',
      guide: cases + 'partition/README.md',
      source: 'evidence/theorem-sources/families/partition/dp/Submission.lean'
    },
    fibonacci: {
      title: 'Why keep two Fibonacci numbers?',
      example: 'The sequence begins 0, 1, 1, 2, 3, 5, 8, 13. The pair (2, 3) begins at index 3. Two doubling identities give (8, 13), the pair beginning at index 6.',
      move: 'Keep just enough information to take the next step. Prove both entries of the pair correct together, then read out the first.',
      limit: 'A lone 1 occurs at indices 1 and 2. Their next values are 1 and 2, so that lone value cannot determine its successor.',
      exact: 'With a = F(m) and b = F(m+1), the doubling identities give F(2m) = a(2b−a) and F(2m+1) = a² + b². The recursive Lean invariant uses n at most the available fuel.',
      support: 'The historical Lean source proves the pair invariant and the final projection. A particular expression-sharing variant increased the measured instruction count.',
      guide: cases + 'fibonacci/README.md',
      source: 'evidence/theorem-sources/families/fibonacci/fd/Submission.lean'
    },
    sha256: {
      title: 'Can we avoid building a list of pairs?',
      example: 'One SHA-256 round needs a constant and a schedule word. Read one item from each list, update the running hash state, and repeat with the remaining items.',
      move: 'Show the first round makes the same update in both programs, for any starting state. Then apply that argument to the rest of the lists.',
      limit: 'Either list can run out first. Both programs must stop there and return the current state.',
      exact: 'For arbitrary finite lists of constants and schedule words and any starting digest, direct traversal gives the same rounds as first pairing the lists element by element.',
      support: 'The equality is in the Lean source. The local instruction comparison covers one four-step input and the proof file grew on that pair.',
      guide: 'findings/sha256.md', source: 'evidence/sources/sha256/b/Submission.lean'
    },
    polydisc: {
      title: 'Can we remove leading zeros as we compute?',
      example: 'A polynomial is stored as a list of coefficients. If subtraction makes its leading coefficient zero, continue down the list. Once a nonzero coefficient appears, keep it and compute the remaining differences normally.',
      move: 'Prove one cancellation gives exactly the same coefficient list as subtracting first and trimming afterwards. Use this equality at every recursive step.',
      limit: 'Check empty input lists as well as calculations that return no result. Both versions must agree on those outcomes.',
      exact: 'Fused and ordinary cancellation with trimming agree for every pair of input coefficient lists. The equality carries through the normal-resultant computation, including its failure cases.',
      support: 'The helper and its transport have Lean source. For the selected measured target, the instruction difference lay within baseline variation.',
      guide: cases + 'polydisc/README.md',
      source: 'evidence/theorem-sources/families/polydisc/fused-defs/FusedDefs.lean'
    }
  };

  function element(tag, text, className) {
    const el = document.createElement(tag);
    if (text !== undefined) el.textContent = text;
    if (className) el.className = className;
    return el;
  }

  function links(container, routes, sourceEdition = edition) {
    node(container).replaceChildren(...routes.map(([label, path, linkEdition = sourceEdition]) => {
      const a = element('a', label);
      a.href = linkEdition + path;
      a.target = '_blank';
      a.rel = 'noopener noreferrer';
      return a;
    }));
  }

  const mod = (x, n) => ((x % n) + n) % n;
  const orbits = new Map();
  function finiteOrbit(n) {
    if (orbits.has(n)) return orbits.get(n);
    let row = Array.from({ length: n }, (_, i) => Number(i !== 0 && i % 4 !== 3));
    const seen = new Map();
    const rows = [];
    let key = row.join('');
    while (!seen.has(key)) {
      seen.set(key, rows.length);
      rows.push(row);
      row = nextRow(row);
      key = row.join('');
    }
    const entry = seen.get(key);
    const repeat = rows.length;
    rows.push(row);
    const orbit = { rows, entry, repeat, period: repeat - entry };
    orbits.set(n, orbit);
    return orbit;
  }

  const differs = (row, site, time) => row[site] !== Number(mod(site - 2 * time, 4) !== 3);
  function pulseCentre(row, time) {
    const n = row.length;
    const changed = [];
    for (let i = 0; i < n; i++) if (differs(row, i, time)) changed.push(i);
    if (changed.length < 2) return changed[0] ?? 0;
    let widest = -1;
    let arcStart = 0;
    changed.forEach((site, i) => {
      const next = changed[(i + 1) % changed.length];
      const gap = mod(next - site, n);
      if (gap > widest) {
        widest = gap;
        arcStart = next;
      }
    });
    return mod(arcStart + Math.floor((n - widest) / 2), n);
  }

  function zeroStarts(row, length) {
    const sites = [];
    for (let i = 0; i < row.length; i++) {
      let run = 0;
      while (run < length && row[(i + run) % row.length] === 0) run++;
      if (run === length) sites.push(i);
    }
    return sites;
  }

  const svgNS = 'http://www.w3.org/2000/svg';
  function mark(tag, attributes, text) {
    const el = document.createElementNS(svgNS, tag);
    for (const [key, value] of Object.entries(attributes)) el.setAttribute(key, value);
    if (text !== undefined) el.textContent = text;
    return el;
  }

  function drawCells() {
    const svg = node('matrix');
    const w = Math.floor(svg.getBoundingClientRect().width);
    if (!w) return;
    const n = state.width;
    const t = state.step;
    const { rows, entry, repeat } = finiteOrbit(n);
    const tickFont = parseFloat(getComputedStyle(svg).fontSize);
    const left = Math.max(41, Math.ceil(String(repeat).length * tickFont * .7) + 20);
    const right = Math.max(52, Math.ceil(tickFont * 3.8)), rowHeight = 30, top = 25;
    const cellArea = w - left - right;
    const minCellWidth = n <= 12 ? 14 : 18;
    const count = Math.min(n, Math.max(4, Math.min(24, Math.floor(cellArea / minCellWidth))));
    const pitch = cellArea / count;
    const start = count === n ? 0 : mod(pulseCentre(rows[t], t) - Math.floor(count / 2), n);
    const sites = Array.from({ length: count }, (_, i) => (start + i) % n);
    const rowCount = Math.min(7, repeat + 1);
    const first = Math.max(0, Math.min(t - 3, repeat - rowCount + 1));
    const compare = t === repeat && repeat - entry > rowCount;
    const times = compare ? [entry, repeat - 2, repeat - 1, repeat] : Array.from({length: rowCount}, (_, i) => first + i);
    const gap = compare ? 20 : 0;
    const height = top + times.length * rowHeight + gap;
    const interval = count === n ? 'All ' + n + ' indexed sites' : 'Window of ' + count + ' sites, from ' + start + ' to ' + sites[count - 1] + (start > sites[count - 1] ? ' across site zero' : '');
    const title = mark('title', { id: 'lkwo-orbit-title' }, 'Rule 110 space-time diagram on ' + n + ' cells');
    const description = 'The diagram shows steps ' + times.join(', ') + '. ' + interval + '. The selected row at step ' + t + ' reads ' + sites.map(i => rows[t][i]).join('') + ' in this window. It has ' + zeroStarts(rows[t], 2).length + ' cyclic zero pairs on the full ring.';
    const drawing = document.createDocumentFragment();
    drawing.append(title, mark('desc', { id: 'lkwo-orbit-desc' }, description));
    function label(x, y, text, anchor = 'middle', style = '') {
      drawing.append(mark('text', { x, y, 'text-anchor': anchor, class: style }, text));
    }
    label(1, 15, 'Step', 'start', 'text-small lkwo-locus');
    label(w - 1, 15, '00 pairs', 'end', 'text-small lkwo-locus');
    const tickStride = Math.max(1, Math.ceil((String(n - 1).length * tickFont * .62 + 6) / pitch));
    sites.forEach((site, j) => {
      if (j % tickStride === 0) {
        label(left + (j + .5) * pitch, 15, site, 'middle', 'text-small lkwo-locus');
      }
    });
    if (compare) label(w / 2, top + rowHeight + 13, 'Intervening steps omitted', 'middle', 'text-small lkwo-locus');
    for (const [index, time] of times.entries()) {
      const row = rows[time];
      const y = top + index * rowHeight + (index > 0 ? gap : 0);
      const mid = y + rowHeight / 2;
      const marker = n >= 12 && time >= entry && (time - entry) % 3 === 0 ? zeroStarts(row, 3)[0] : undefined;
      if (time === t) {
        drawing.append(mark('polygon', { points: '1,' + (mid - 4) + ' 7,' + mid + ' 1,' + (mid + 4), class: 'lkwo-picker' }));
      }
      label(left - 7, mid + 4, time, 'end', time === t ? '' : 'lkwo-locus');
      label(w - 12, mid + 4, zeroStarts(row, 2).length, 'end');
      sites.forEach((site, j) => {
        const x = left + j * pitch, centre = x + pitch / 2;
        drawing.append(mark('rect', { x: x + 1, y: y + 1, width: pitch - 2, height: rowHeight - 3, rx: 2, 'data-step': time, 'data-site': site, class: row[site] ? 'lkwo-one' : 'lkwo-zero' }));
        label(centre, mid + 4, row[site]);
        if (marker !== undefined && mod(site - marker, n) < 3) {
          const half = Math.min(8, pitch * .3);
          drawing.append(mark('line', { x1: centre - half, x2: centre + half, y1: mid + 8.5, y2: mid + 8.5, 'data-step': time, 'data-site': site, class: 'lkwo-cell-mark' }));
        }
      });
    }
    svg.setAttribute('viewBox', '0 0 ' + w + ' ' + height);
    svg.style.height = height + 'px';
    svg.replaceChildren(drawing);
    node('slice').textContent = interval + '. ' + (n >= 12 ? 'Underlining tracks the 000 marker every third step from step 2. ' : '') + 'The last column counts adjacent 00 pairs on the whole ring. A run of 000 counts twice.';
  }

  let guideWidth;
  function renderCycleGuide(n, orbit) {
    if (n === guideWidth) return;
    guideWidth = n;
    const { entry, period, repeat } = orbit;
    node('cycle-question').textContent = 'Why does one cycle take ' + period + ' steps?';
    node('show-shift').hidden = n < 12;
    let steps;
    if (n >= 12) {
      node('orbit-result').textContent = 'For this starting pattern on 12, 16, 20, … cells, the first row that repeats is the one at step 2. One cycle takes one and a half times the number of cells.';
      steps = [
        'Watch the three zeros. At step 2 the only 000 starts at site 1. At step 5 the whole row has moved two places right and 000 starts at site 3. The same local rule applies at every site, so the shift repeats every three updates.',
        'Why rule out the steps in between? At steps 2, 3 and 4 the rows have 2, 3 and 1 adjacent zero pairs. Rotation preserves those counts. Only the first of the three phases can match the step-2 row.',
        'The marker returns to its numbered site after ' + n + ' ÷ 2 = ' + (n / 2) + ' moves. Each takes three updates, giving ' + (n / 2) + ' × 3 = ' + period + ' updates. From step 2, that lands at step ' + repeat + '.',
        'Step 1 has no adjacent zeros. Every row on the cycle has at least one pair, so step 1 never recurs. If step 0 recurred, its next row would recur too. This pins down the start of the cycle.'
      ];
    } else {
      node('orbit-result').textContent = n === 4
        ? 'Four cells give an exceptional case. The row at step 1 repeats two updates later.'
        : 'Eight cells give an exceptional case. The starting row itself comes back for the first time after 16 updates.';
      steps = n === 4 ? [
        'The complete sequence begins 0110, 1110, 1011, 1110. The first repetition is 1110.',
        'It first appeared at step 1 and comes back at step 3. That leaves two updates per cycle.'
      ] : [
        'The short ring wraps neighbouring positions together. At step 5 the local pattern differs from the one used in the proof for widths of 12 and above.',
        'The sixteen rows at steps 0 through 15 are all different. At step 16 the entire starting row appears again. The first comparison row is step 0.'
      ];
    }
    node('proof-steps').replaceChildren(...steps.map(text => element('li', text)));
    node('orbit-evidence').textContent = n < 12
      ? 'The small-ring Lean proof checks the exact cycle on this seed. The grid can compare step ' + entry + ' with step ' + repeat + '.'
      : 'The grid computes this one ring. The written proof counts pairs. Lean, the language used to check the proof step by step, verifies the same theorem for every allowed width using local patterns.';
  }

  function renderOrbit() {
    const orbit = finiteOrbit(state.width);
    const { entry, period, repeat, rows } = orbit;
    renderCycleGuide(state.width, orbit);
    const t = state.step;
    node('width').value = String(state.width);
    node('entry').textContent = 'Step ' + entry;
    node('period').textContent = period + ' steps';
    node('repeat').textContent = 'Step ' + repeat;
    node('step').max = String(repeat);
    node('step').value = String(t);
    node('selected').value = String(t);
    node('jump').textContent = t === repeat ? 'Back to step ' + entry : 'Compare steps ' + entry + ' and ' + repeat;
    const triples = zeroStarts(rows[t], 3);
    let phase;
    if (t === repeat) phase = 'Every cell is back in the same position as at step ' + entry + '. The elapsed time is ' + repeat + ' − ' + entry + ' = ' + period + ' updates.';
    else if (state.width < 12) phase = 'Width ' + state.width + ' has its own exact cycle. ' + (t === entry ? 'This row is the cycle entry.' : t < entry ? 'The cycle starts at the next update.' : 'This row is on the cycle.');
    else if (t === 0) phase = 'The pulse begins with one changed bit at site zero.';
    else if (t === 1) phase = 'This row has no adjacent zeros. Every later row has at least one such pair.';
    else if (t === entry) phase = 'At step ' + entry + ', look for the only run of three zeros. It starts at site ' + triples[0] + '. Compare its position at step 5.';
    else if ((t - entry) % 3 === 0) phase = 'Every three updates the cycle-entry pattern moves two sites right. Its unique run of three zeros now starts at site ' + triples[0] + '.';
    else phase = 'This phase has ' + zeroStarts(rows[t], 2).length + ' adjacent zero ' + (zeroStarts(rows[t], 2).length === 1 ? 'pair' : 'pairs') + '. The cycle-entry row has two.';
    node('phase').textContent = phase;
    const small = state.width < 12;
    links('orbit-links', [
      ['Written proof', 'theorems/rule110/RING-WIDTHS.md'],
      ['Lean proof', small ? 'theorems/rule110/second-pass/Rule110SmallRings.lean' : 'theorems/rule110/all-widths/Rule110AllWidths.lean'],
      ['Verification record', 'verification/manifests/rule110-' + (small ? 'second-pass' : 'all-widths') + '-4.35.0.json'],
      ['Transfer to other rings', 'theorems/rule110/RING-WIDTHS.md#rows-with-spatial-symmetry']
    ]);
    drawCells();
  }

  const format = new Intl.NumberFormat('en-GB', { maximumFractionDigits: 9 });
  const rounded = new Intl.NumberFormat('en-GB', { maximumFractionDigits: 2 });
  const units = {
    Ir: { scale: 1e6, short: 'million', exact: 'Callgrind instruction references', down: 'fewer', up: 'more' },
    instructions: { scale: 1e6, short: 'million', exact: 'displayed instructions', down: 'fewer', up: 'more' },
    B: { scale: 1e6, short: 'MB', exact: 'bytes', down: 'smaller', up: 'larger' },
    s: { scale: 1, short: 's', exact: 'seconds', down: 'less time', up: 'more time' },
    ns: { scale: 1e9, short: 's', exact: 'nanoseconds', down: 'less time', up: 'more time' },
    KiB: { scale: 1024 * 1024, short: 'GiB', exact: 'KiB of resident memory', down: 'lower', up: 'higher' }
  };
  function definition(label, value) {
    const row = element('div');
    row.append(element('dt', label), element('dd', value));
    return row;
  }

  function renderStudy() {
    const study = studies[state.study];
    node('study').value = state.study;
    node('comparison').textContent = study.arms;
    node('cohort').textContent = study.scope;
    node('boundary').textContent = study.boundary;
    let numberNote = 'The before and after values above are rounded. The percentages use the original figures below.';
    if (['sha', 'prime', 'halo'].includes(state.study)) numberNote += ' A median is the middle of the sorted observations, averaging the middle two when the count is even.';
    if (state.study === 'sha' || state.study === 'lemma') numberNote += ' One MB is one million bytes.';
    if (state.study === 'support') numberNote += ' One second is a billion nanoseconds. One GiB is 1,048,576 KiB.';
    node('number-note').textContent = numberNote;
    const exact = [];
    const entries = study.values.map(([label, before, after, unit]) => {
      const item = element('div', undefined, 'lkwo-measure');
      const delta = 100 * (after - before) / before;
      const display = units[unit];
      const change = Math.abs(delta).toFixed(2) + '% ' + (delta < 0 ? display.down : display.up);
      const term = element('dt');
      term.append(element('span', label), element('span', change, 'lkwo-delta'));
      const data = element('dd');
      for (const [when, value] of [['Before', before], ['After', after]]) {
        data.append(element('span', when + ' ' + rounded.format(value / display.scale) + ' ' + display.short, 'lkwo-number'));
      }
      exact.push(definition(label, 'Before ' + format.format(before) + ' ' + display.exact + '. After ' + format.format(after) + ' ' + display.exact + '.'));
      item.append(term, data);
      return item;
    });
    node('measures').replaceChildren(...entries);
    node('exact-measures').replaceChildren(...exact);
    links('measure-links', [['Code and case study', study.detail], ['Recorded data', study.receipt], ['Trade-offs between costs', 'RESULTS.md#pareto-frontiers']]);
  }

  function renderPredecessors() {
    const target = state.target;
    node('target').value = target;
    const earlier = [];
    for (let i = 0; i < 2 ** target.length; i++) {
      const word = target.length ? i.toString(2).padStart(target.length, '0') : '';
      if (nextRow(Array.from(word, Number)).join('') === target) earlier.push(word);
    }
    const previous = node('previous');
    previous.replaceChildren();
    if (!target.length) {
      previous.textContent = 'The empty ring has exactly one earlier row, the empty row itself.';
    } else if (!earlier.length) {
      previous.textContent = 'None of the ' + (2 ** target.length) + ' possible earlier rows produces ' + target + '.';
    } else {
      previous.append('Earlier rows (' + earlier.length + ')  ');
      earlier.forEach((word, i) => {
        if (i) previous.append(' · ');
        previous.append(element('code', word));
      });
    }
    const counts = returnCounts(target);
    const trace = counts.reduce((sum, count) => sum + count, 0);
    node('path-count').textContent = 'For this example the starting pairs 00, 01, 10 and 11 contribute ' + counts.join(' + ') + ' = ' + trace + ' closed walks.' + (target.length ? ' This matches the count of earlier rows.' : ' Each pair can stay put for zero steps. This explains why the counting theorem needs positive width.');
  }

  const offset = i => i < 0 ? '−' + (-i) : i > 0 ? '+' + i : '0';
  function renderCone() {
    const depth = state.depth;
    const left = -Math.ceil(2 * depth / 3);
    node('depth').value = String(depth);
    node('depth-label').value = String(depth);
    const positions = [];
    for (let i = -depth; i <= depth; i++) positions.push(element(i < left ? 's' : 'span', offset(i)));
    const sites = node('sites');
    sites.style.gridTemplateColumns = 'repeat(' + positions.length + ', minmax(0, 1fr))';
    sites.replaceChildren(...positions);
    const caption = depth === 0
      ? 'Before any update, site zero reads only its own bit.'
      : 'After ' + depth + (depth === 1 ? ' update' : ' updates') + ', positions ' + offset(left) + ' through ' + offset(depth) + ' determine site zero. Each endpoint can change the answer on some starting row.';
    node('span').textContent = caption + (-depth < left ? ' Crossed-out positions can be discarded.' : '');
  }

  function renderStrategy() {
    const theorem = strategies[state.family];
    node('family').value = state.family;
    node('move').textContent = theorem.title;
    node('example').textContent = theorem.example;
    const predecessors = state.family === 'rule110';
    node('predecessors').hidden = !predecessors;
    node('path-count').hidden = !predecessors;
    if (predecessors) renderPredecessors();
    node('cone').hidden = state.family !== 'cone';
    if (state.family === 'cone') renderCone();
    node('method').replaceChildren(definition('How the proof works', theorem.move), definition('Where to take care', theorem.limit));
    node('exact-statement').textContent = theorem.exact;
    node('exact-evidence').textContent = theorem.support;
    links('strategy-links', [['Read the argument', theorem.guide], [theorem.sourceLabel || 'Lean proof', theorem.source], ['Try a related problem', 'methodology/STRATEGIES.md']]);
  }

  function renderGridCoverage() {
    node('block-width').value = state.blockWidth;
    const all = state.blockWidth === 'all';
    const selected = sweepWidths.filter(row => all || String(row.cells) === state.blockWidth);
    const programs = selected.reduce((total, row) => total + 96 * row.gathers, 0);
    const timed = selected.reduce((total, row) => total + row.timed, 0);
    node('sweep-programs').textContent = format.format(programs);
    node('sweep-checks').textContent = format.format(programs * 25);
    node('sweep-timed').textContent = format.format(timed);
    if (all) {
      node('sweep-coverage').textContent = 'The first round timed 32 programs. The second added eight at wider block sizes.';
    } else if (timed === 0) {
      node('sweep-coverage').textContent = 'The two timing rounds skipped 16-cell blocks. Their performance is unknown from these runs.';
    } else {
      const methods = selected[0].gathers;
      node('sweep-coverage').textContent = 'At this width the generator supported ' + (methods === 1 ? 'one bit-gathering method.' : methods + ' bit-gathering methods.') + ' Each method had 96 possible settings.';
    }
  }

  function discoveryRow(values, heading = false) {
    const row = element('tr');
    values.forEach((value, column) => {
      const header = heading || column === 0;
      const cell = element(header ? 'th' : 'td', value, column ? 'text-end' : undefined);
      if (header) cell.scope = heading ? 'col' : 'row';
      row.append(cell);
    });
    return row;
  }

  function renderDiscovery() {
    const example = sweepExamples[state.sweepExample];
    const widening = state.sweepExample === 'widening';
    const comparison = widening && state.sweepPair === 'mixed' ? mixedWidthComparison : example;
    node('sweep-example').value = state.sweepExample;
    node('sweep-pair').value = state.sweepPair;
    node('pair-label').hidden = !widening;
    node('sweep-question').textContent = example.question;
    node('sweep-caption').textContent = comparison.caption;
    node('sweep-columns').replaceChildren(discoveryRow(comparison.columns, true));
    node('sweep-rows').replaceChildren(...comparison.rows.map(row => discoveryRow(row)));
    node('sweep-observation').textContent = comparison.observation;
    node('sweep-next').textContent = example.next;
    node('sweep-meaning').textContent = example.meaning;
    links('sweep-links', example.routes, example.edition);
  }

  function buildGridControls() {
    fieldNames.forEach((key, i) => {
      const field = gridOptions[key];
      const id = 'lkwo-param-' + key;
      const label = element('label', field.label, 'form-label');
      label.htmlFor = id;
      const select = element('select', undefined, 'form-select');
      select.id = id;
      for (const [value, title] of Object.entries(field.values)) select.add(new Option(title, value));
      select.addEventListener('change', () => changeParameter(key, select.value));
      label.append(select);
      node(i < 4 ? 'grid-main' : 'grid-extra').append(label);
    });
  }

  function changeParameter(key, value) {
    const old = gridById.get(state.gridId).config;
    const cfg = { ...old, [key]: typeof old[key] === 'number' ? Number(value) : value };
    let note = '';
    if (!gathersAt.get(cfg.width)?.has(cfg.gather)) {
      cfg.gather = 'butterfly';
      note = 'The previous gathering method is unavailable at this width. The explorer selected masks and shifts. ';
    }
    const row = gridByConfig.get(configKey(cfg));
    if (!row) return;
    state.gridId = row.id;
    renderExplorer(note);
    save();
  }

  function renderExplorer(notice = '') {
    const row = gridById.get(state.gridId);
    for (const field of fieldNames) node('param-' + field).value = String(row.config[field]);
    for (const opt of node('param-gather').options) opt.disabled = !gathersAt.get(row.config.width).has(opt.value);
    const timed = Boolean(row.timing);
    node('grid-frontier').hidden = !timed;
    node('grid-neighbour').hidden = timed;
    node('grid-metrics').hidden = !timed;
    node('grid-cases').hidden = !timed;
    node('grid-identity').textContent = row.id;
    node('explorer-link').href = '#' + selectionRoute('explorer');
    const routes = [['Configuration and samples (JSON)', dataLink, '']];
    if (timed) {
      const first = row.timing.round === 'first';
      node('grid-status').textContent = first ? 'Timed in the first 32-design round' : 'Timed in the eight-design widening round';
      node('grid-note').textContent = notice + 'The model matched 25 finite reference cases. The timer replayed three inputs, with three runs per input.';
      node('grid-metrics').replaceChildren(
        definition('Sum of median replay times', format.format(row.costs[0] / 1e6) + ' ms'),
        definition('Highest replay memory', format.format(row.costs[1]) + ' KiB')
      );
      node('grid-case-rows').replaceChildren(...row.timing.cases.map(([input, ns, kib]) =>
        discoveryRow([String(Math.floor(input / 4294967296)), format.format(ns), format.format(kib)])));
    } else {
      const distance = other => fieldNames.reduce((total, f) => total + Number(row.config[f] !== other.config[f]), 0);
      const nearest = timedGrid.reduce((best, other) => distance(other) < distance(best) ? other : best);
      const changed = distance(nearest);
      node('grid-neighbour').dataset.design = nearest.id;
      node('grid-status').textContent = 'Finite checks only';
      node('grid-note').textContent = notice + 'The model matched 25 finite reference cases. Neither timing round measured this design. A nearby timed design differs in ' + changed + (changed === 1 ? ' setting.' : ' settings.');
      node('grid-metrics').replaceChildren();
      node('grid-case-rows').replaceChildren();
    }
    routes.push(['Finite-check scope', sweepGuide + '#finite-output-checks', publicEdition]);
    links('grid-records', routes);
  }

  const resource = {
    replayMs: {short:'Time', label:'Sum of median replay times', axis:'Replay time (ms)', scale:1e6, display:'ms', digits:6, unit:'ns'},
    wallS: {short:'Time', label:'Summed replay wall time', axis:'Replay time (s)', scale:1e9, display:'s', digits:3, unit:'ns'},
    rssMiB: {short:'Memory', label:'Peak replay memory', axis:'Peak replay memory (MiB)', scale:1024, display:'MiB', digits:3, unit:'KiB'},
    rssGiB: {short:'Memory', label:'Peak replay memory', axis:'Peak replay memory (GiB)', scale:1048576, display:'GiB', digits:3, unit:'KiB'},
    ir: {short:'Instructions', label:'Callgrind instruction references', axis:'Callgrind Ir (millions)', scale:1e6, display:'million Ir', digits:3, unit:'Ir'},
    target: {short:'Target export', label:'Largest per-input target export', axis:'Target export (MB)', scale:1e6, display:'MB', digits:6, unit:'B'},
    comparator: {short:'Comparator export', label:'Full comparator export', axis:'Comparator export (MB)', scale:1e6, display:'MB', digits:6, unit:'B'},
    certificate: {short:'Proof export', label:'Full correctness export', axis:'Correctness export (MB)', scale:1e6, display:'MB', digits:6, unit:'B'}
  };
  function scaledCost(metric, raw) {
    return (raw / metric.scale).toLocaleString('en-GB', {maximumFractionDigits:metric.digits}) + ' ' + metric.display;
  }
  function roundCohort(key) {
    const wide = key === 'wide';
    return {
      dimensions: ['replayMs', 'rssMiB'],
      rows: timedGrid.filter(row => row.timing.round === key).map(row => {
        const cfg = row.config;
        const setting = wide ? cfg.lane_bits + '-bit · ' + (cfg.packing === 'direct' ? 'rebuild' : 'reuse') : row.id.slice(0, 8);
        return { id: row.id, label: cfg.width + ' cells · ' + setting, values: row.costs };
      }),
      scope: 'One local Rule 110 screen (' + (wide ? 'eight widening' : '32 initial') + ' designs). Each time sums three per-input medians at 2, 4 and 8 updates, with three replays per input. Memory is the largest peak RSS across those nine replays. Small gaps can reflect run-to-run variation.',
      routes: [['Round and sample data (JSON)', dataLink, ''], ['Measurement scope', sweepGuide + '#local-lean-replay', publicEdition]]
    };
  }
  const cohorts = {
    wide: roundCohort('wide'),
    first: roundCohort('first'),
    mertens: {
      dimensions: ['ir','rssMiB','target'], rows: records.publicRows.mertens,
      scope: 'Six matched inputs. Instructions sum one local Callgrind reading per input. Memory is the maximum from native replays. Export size is the largest per-input computation target. The instruction gap between the two odd-tail programs is smaller than the observed variation when replaying identical exports.',
      routes: [['Four-way measurements', evidence + 'recovered/mertens-fourway.json'], ['Measurement scope', 'evidence/EXPERIMENT-SCOPE.md#comparable-resource-frontiers']]
    },
    permanent: {
      dimensions: ['wallS','rssGiB','comparator'], rows: records.publicRows.permanent,
      scope: 'Each implementation ran the same 15 cases in a separate evaluator run, with one retained time per case. The totals sum those wall times and use the highest per-case replay memory. The full comparator export is a separate byte count for the same implementation.',
      routes: [['Three-way measurements', evidence + 'recovered/permanent-threeway.json'], ['Measurement scope', 'evidence/EXPERIMENT-SCOPE.md#comparable-resource-frontiers']]
    },
    sha: {
      dimensions: ['ir','certificate'], rows: records.publicRows.sha,
      scope: 'One four-step target. Two local Callgrind replays per version give the median instruction count. The other resource is the size of the full correctness export for that version. The source and replay receipts identify both boundaries.',
      routes: [['Replay and proof exports', evidence + 'sha256-replay.json'], ['SHA-256 case study', cases + 'sha256/README.md']]
    }
  };
  const objectiveIndices = {all:[0,1,2], xy:[0,1], xz:[0,2], yz:[1,2]};
  const validObjectives = (cohort, mode) => mode === 'all' || (cohort.dimensions.length === 3 && Object.hasOwn(objectiveIndices, mode));
  function dominates(a, b, indices) {
    return indices.every(i => a.values[i] <= b.values[i]) && indices.some(i => a.values[i] < b.values[i]);
  }
  let plotState;

  function renderPareto(notice = '') {
    const group = cohorts[state.cohort];
    if (!validObjectives(group, state.objectives)) state.objectives = 'all';
    const indices = objectiveIndices[state.objectives].filter(i => i < group.dimensions.length);
    const available = group.rows.filter(row => indices.every(i => Number.isFinite(row.values[i])));
    const frontier = available.filter(row => !available.some(other => dominates(other, row, indices)));
    const frontierIds = new Set(frontier.map(row => row.id));
    const shown = state.frontierOnly ? frontier : available;
    const selected = shown.find(row => row.id === state.paretoId) || shown[0];
    state.paretoId = selected.id;
    plotState = {group, indices, available, frontier, frontierIds, shown, selected};

    node('pareto-cohort').value = state.cohort;
    node('objective-label').hidden = group.dimensions.length < 3;
    const options = group.dimensions.length === 3 ? ['all','xy','xz','yz'] : ['all'];
    node('objectives').replaceChildren(...options.map(id => {
      const label = id === 'all' ? (group.dimensions.length === 3 ? 'All three resources' : 'Both resources') :
        objectiveIndices[id].map(i => resource[group.dimensions[i]].short).join(' + ');
      return new Option(label, id);
    }));
    node('objectives').value = state.objectives;
    node('frontier-only').checked = state.frontierOnly;
    node('pareto-point').replaceChildren(...shown.map(row => new Option(row.label, row.id)));
    node('pareto-point').value = selected.id;
    node('pareto-count').textContent = frontier.length + ' of ' + available.length + ' measured designs ' +
      (frontier.length === 1 ? 'is' : 'are') + ' on the observed frontier for these ' + (indices.length === 3 ? 'three' : 'two') + ' resources.';
    node('pareto-scope').textContent = group.scope;
    const grid = gridById.get(selected.id);
    node('point-actions').hidden = !grid;
    node('point-name').hidden = !grid;
    if (grid) {
      const cfg = grid.config;
      node('point-name').textContent = cfg.width + ' cells per block, ' + cfg.lane_bits + '-bit spacing. ' +
        [gridOptions.gather.values[cfg.gather], gridOptions.constants.values[cfg.constants], gridOptions.packing.values[cfg.packing]].join(' · ');
    } else node('point-name').textContent = selected.label;
    node('point-metrics').replaceChildren(...group.dimensions.map((dim, i) => {
      const metric = resource[dim];
      const label = metric.label + (indices.includes(i) ? '' : ' (outside this comparison)');
      return definition(label, Number.isFinite(selected.values[i]) ? scaledCost(metric, selected.values[i]) : 'Unmeasured');
    }));
    node('point-exact').replaceChildren(...group.dimensions.map((dim, i) => {
      const metric = resource[dim];
      return definition(metric.label, Number.isFinite(selected.values[i]) ? format.format(selected.values[i]) + ' ' + metric.unit : 'Unmeasured');
    }));
    const witness = frontier.find(other => dominates(other, selected, indices));
    let status;
    if (witness) {
      const saved = indices.filter(i => witness.values[i] < selected.values[i]).map(i => resource[group.dimensions[i]].short.toLowerCase());
      status = 'Outside the frontier. ' + witness.label + ' has lower ' + saved.join(' and ') + ' and is at least as good on every selected resource.';
    } else {
      const alternatives = frontier.filter(other => indices.some(i => other.values[i] < selected.values[i]));
      const byFirstCost = other => Math.abs(other.values[indices[0]] - selected.values[indices[0]]);
      const alternative = alternatives.sort((a,b) => byFirstCost(a) - byFirstCost(b))[0];
      if (alternative) {
        const difference = i => {
          const metric = resource[group.dimensions[i]];
          const d = Math.abs(alternative.values[i] - selected.values[i]);
          return (metric.unit === 'ns' ? scaledCost(metric, d) : format.format(d) + ' ' + metric.unit);
        };
        const effects = (direction) => indices
          .filter(i => Math.sign(alternative.values[i] - selected.values[i]) === direction)
          .map(i => resource[group.dimensions[i]].short.toLowerCase() + ' by ' + difference(i))
          .join(' and ');
        status = 'On the frontier. In this comparison, ' + alternative.label + ' reduced ' + effects(-1) +
          ' and increased ' + effects(1) + '.';
      } else status = 'On the frontier. This design matches or improves every other measured design on the selected resources.';
    }
    if (notice) status = notice + ' ' + status;
    node('point-status').textContent = status;
    node('pareto-link').href = '#' + selectionRoute('pareto');
    const note = indices.length === 3
      ? 'Position shows ' + resource[group.dimensions[indices[0]]].short.toLowerCase() + ' and ' + resource[group.dimensions[indices[1]]].short.toLowerCase() + '. The frontier also accounts for ' + resource[group.dimensions[indices[2]]].short.toLowerCase() + '.'
      : 'Lower and farther left indicate smaller costs. Only the marked points are measurements.';
    node('plot-reading').textContent = note;
    links('pareto-records', group.routes);
    drawPareto();
  }

  function axisFor(values, targetTicks) {
    const lo = Math.min(...values), hi = Math.max(...values);
    const span = hi - lo || Math.max(Math.abs(hi) * .1, .001);
    const min = Math.max(0, lo - span * .10), max = hi + span * .10;
    const guess = (max - min) / (targetTicks - 1);
    const power = 10 ** Math.floor(Math.log10(guess));
    const step = ([1, 2, 2.5, 5, 10].find(value => value * power >= guess) || 10) * power;
    const ticks = [];
    for (let i = Math.ceil(min / step); i <= Math.floor(max / step); i++) ticks.push(Number((i * step).toPrecision(12)));
    return { min, max, ticks };
  }

  function drawPareto() {
    if (!plotState) return;
    const svg = node('pareto-chart');
    const width = Math.floor(svg.getBoundingClientRect().width);
    if (width < 80) return;
    const {group, indices, available, frontier, frontierIds, shown, selected} = plotState;
    const [xi, yi] = indices;
    const xm = resource[group.dimensions[xi]], ym = resource[group.dimensions[yi]];
    const xa = axisFor(available.map(row => row.values[xi] / xm.scale), width < 440 ? 4 : 7);
    const ya = axisFor(available.map(row => row.values[yi] / ym.scale), 5);
    const height = 245, top = 32, bottom = height - 46;
    const textSize = parseFloat(getComputedStyle(svg).fontSize) || 14;
    const left = Math.max(36, ...ya.ticks.map(t => format.format(t).length * textSize * .54 + 9));
    const right = width - 14;
    const atX = v => left + (v / xm.scale - xa.min) / (xa.max - xa.min) * (right - left);
    const atY = v => bottom - (v / ym.scale - ya.min) / (ya.max - ya.min) * (bottom - top);
    const nodes = document.createDocumentFragment();
    const label = (x,y,anchor,content) => nodes.append(mark('text',{x,y,'text-anchor':anchor,class:'text-small'},content));
    nodes.append(mark('title',{id:'lkwo-plot-title'},'Observed Pareto frontier, ' + xm.axis + ' and ' + ym.axis),
      mark('desc',{id:'lkwo-plot-desc'},node('pareto-count').textContent + ' ' + node('pareto-legend').textContent + ' Inspect any point with the design selector.'));
    label(1,16,'start',ym.axis);
    label((left+right)/2,height-3,'middle',xm.axis);
    ya.ticks.forEach(t => {
      const y = atY(t * ym.scale);
      nodes.append(mark('line',{x1:left,x2:right,y1:y,y2:y,class:'lkwo-gridline'}));
      label(left-5,y+4,'end',format.format(t));
    });
    xa.ticks.forEach(t => {
      const x = atX(t * xm.scale);
      nodes.append(mark('line',{x1:x,x2:x,y1:top,y2:bottom,class:'lkwo-gridline'}));
      label(x,bottom+17,x > width-32 ? 'end' : 'middle',format.format(t));
    });
    if (indices.length === 2 && frontier.length > 1) {
      const sorted = [...frontier].sort((a,b) => a.values[xi] - b.values[xi] || b.values[yi] - a.values[yi]);
      const path = sorted.map((r,i) => i === 0 ? 'M' + atX(r.values[xi]) + ' ' + atY(r.values[yi]) :
        'H' + atX(r.values[xi]) + 'V' + atY(r.values[yi])).join(' ');
      nodes.append(mark('path',{d:path,class:'lkwo-stair'}));
    }
    const points = shown.map(row => ({row, x:atX(row.values[xi]), y:atY(row.values[yi])}));
    // Keep every mark at its measured coordinates. A shared hit area cycles
    // through nearby marks; the native select always lists each design.
    points.sort((a,b) => Number(frontierIds.has(a.row.id)) - Number(frontierIds.has(b.row.id)));
    for (const {row,x,y} of points) {
      const frontierPoint = frontierIds.has(row.id);
      const shape = frontierPoint
        ? mark('polygon',{points:[x+','+(y-6),(x+6)+','+y,x+','+(y+6),(x-6)+','+y].join(' '),class:'lkwo-front-mark'})
        : mark('circle',{cx:x,cy:y,r:3.8,class:'lkwo-other-mark'});
      shape.dataset.point = row.id;
      nodes.append(shape);
    }
    nodes.append(mark('circle',{cx:atX(selected.values[xi]),cy:atY(selected.values[yi]),r:9,class:'lkwo-selected-ring'}));
    for (const {row,x,y} of points) {
      const near = points.filter(p => Math.hypot(p.x-x,p.y-y) <= 11);
      const tip = near.map(({row:r}) => r.label + ' · ' + indices.map(i => {
        const metric = resource[group.dimensions[i]];
        return format.format(r.values[i]) + ' ' + metric.unit;
      }).join(', ')).join(' / ');
      const hit = mark('circle',{cx:x,cy:y,r:9,fill:'transparent',class:'cursor-interaction'});
      const title = document.createElementNS(svgNS, 'title');
      title.textContent = tip;
      hit.append(title);
      hit.dataset.selectPoints = near.map(p => p.row.id).join(',');
      hit.dataset.hit = row.id;
      nodes.append(hit);
    }
    svg.setAttribute('viewBox','0 0 ' + width + ' ' + height);
    svg.replaceChildren(nodes);
  }

  const games = new Map([
    ['predecessor', mountPredecessor], ['cancellation', mountCancellation], ['pareto', mountTradeoff]
  ]);
  const gameBoards = new Map();
  function showGame(key, focus) {
    const playing = games.has(key);
    node('games-menu').hidden = playing;
    node('game-play').hidden = !playing;
    if (!playing) {
      if (focus) node('games-menu').querySelector('h2').focus();
      return;
    }
    if (!gameBoards.has(key)) {
      const board = document.createElement('div');
      board.className = 'game-content';
      games.get(key)(board, records);
      node('game-boards').append(board);
      gameBoards.set(key, board);
    }
    for (const [game, board] of gameBoards) board.hidden = game !== key;
    node('game-title').textContent = node('games-menu').querySelector('a[href="#games/' + key + '"] strong').textContent;
    if (focus) node('game-title').focus();
  }

  const storageKey = 'lean-proof-optimisation-v1';

  function showTab(name, { focus = false, updateUrl = true } = {}) {
    state.tab = name;
    for (const tabName of tabs) {
      const selected = tabName === name;
      const tab = node('tab-' + tabName);
      tab.setAttribute('aria-selected', selected);
      tab.tabIndex = selected ? 0 : -1;
      node(tabName).hidden = !selected;
    }
    const panel = node(name);
    panel.tabIndex = 0;
    skip.setAttribute('href', '#' + panel.id);
    if (name === 'games' && updateUrl) showGame('', false);
    if (name === 'pareto') drawPareto();
    if (name === 'orbit') drawCells();
    if (updateUrl) {
      const fragment = [...routes].find(([, tab]) => tab === name)[0];
      if (location.hash !== '#' + fragment) history.pushState(null, '', '#' + fragment);
    }
    if (focus) node('tab-' + name).focus();
  }

  function selectionRoute(name) {
    if (name === 'explorer') return 'explorer?' + new URLSearchParams({ design: state.gridId });
    if (name === 'pareto') return 'pareto?' + new URLSearchParams({
      cohort: state.cohort, design: state.paretoId, resources: state.objectives,
      frontier: state.frontierOnly ? '1' : '0'
    });
    return null;
  }

  function readRoute(event) {
    const [fragment, query] = location.hash.slice(1).split('?');
    const gameRoute = fragment === 'games' || fragment.startsWith('games/');
    const prior = state.tab;
    const name = gameRoute ? 'games' : routes.get(fragment) || 'orbit';
    showTab(name, { updateUrl: false });
    if (gameRoute) showGame(fragment.slice('games/'.length), Boolean(event) && prior === 'games');
    if (query === undefined) return;
    const params = new URLSearchParams(query);
    if (name === 'explorer') {
      const id = params.get('design');
      const valid = gridById.has(id);
      state.gridId = valid ? id : openingDesign;
      renderExplorer(valid ? '' : 'This configuration link is unavailable. Showing the opening design. ');
    }
    if (name === 'pareto') {
      const key = params.get('cohort');
      const id = params.get('design');
      const objectives = params.get('resources');
      const showOnly = params.get('frontier');
      const valid = Object.hasOwn(cohorts, key) && validObjectives(cohorts[key], objectives) &&
        cohorts[key].rows.some(row => row.id === id) && (showOnly === '0' || showOnly === '1');
      state.cohort = valid ? key : 'wide';
      state.objectives = valid ? objectives : 'all';
      state.frontierOnly = valid && showOnly === '1';
      state.paretoId = valid ? id : openingDesign;
      renderPareto(valid ? '' : 'This comparison link is unavailable. Showing the opening comparison.');
      if (valid && plotState.selected.id !== id) {
        const status = node('point-status');
        status.textContent = 'The requested design is outside this filter. ' + status.textContent;
      }
    }
  }

  skip.addEventListener('click', event => {
    event.preventDefault();
    node(state.tab).focus();
    node(state.tab).scrollIntoView({ block: 'start' });
  });

  function save() {
    const fragment = selectionRoute(state.tab);
    if (fragment && location.hash !== '#' + fragment) history.replaceState(null, '', '#' + fragment);
    try {
      sessionStorage.setItem(storageKey, JSON.stringify(state));
    } catch {
      // The views also work when the browser blocks session storage.
    }
  }

  function restore() {
    let saved;
    try {
      saved = JSON.parse(sessionStorage.getItem(storageKey));
    } catch {
      return;
    }
    if (!saved || typeof saved !== 'object') return;
    if (widths.includes(saved.width)) state.width = saved.width;
    const orbit = finiteOrbit(state.width);
    state.step = Number.isInteger(saved.step) ? Math.min(orbit.repeat, Math.max(0, saved.step)) : orbit.entry;
    if (Object.hasOwn(studies, saved.study)) state.study = saved.study;
    if (Object.hasOwn(strategies, saved.family)) state.family = saved.family;
    if (saved.blockWidth === 'all' || sweepWidths.some(row => String(row.cells) === saved.blockWidth)) state.blockWidth = saved.blockWidth;
    if (Object.hasOwn(sweepExamples, saved.sweepExample)) state.sweepExample = saved.sweepExample;
    if (['matched', 'mixed'].includes(saved.sweepPair)) state.sweepPair = saved.sweepPair;
    if (gridById.has(saved.gridId)) state.gridId = saved.gridId;
    if (Object.hasOwn(cohorts, saved.cohort)) state.cohort = saved.cohort;
    state.objectives = validObjectives(cohorts[state.cohort], saved.objectives) ? saved.objectives : 'all';
    if (typeof saved.frontierOnly === 'boolean') state.frontierOnly = saved.frontierOnly;
    if (cohorts[state.cohort].rows.some(row => row.id === saved.paretoId)) state.paretoId = saved.paretoId;
    if (targets.includes(saved.target)) state.target = saved.target;
    if (Number.isInteger(saved.depth) && saved.depth >= 0 && saved.depth <= 6) state.depth = saved.depth;
  }

  node('width').addEventListener('change', event => {
    state.width = Number(event.target.value);
    state.step = finiteOrbit(state.width).entry;
    renderOrbit();
    save();
  });
  node('step').addEventListener('input', event => {
    state.step = Number(event.target.value);
    renderOrbit();
  });
  node('step').addEventListener('change', save);
  node('jump').addEventListener('click', () => {
    const { entry, repeat } = finiteOrbit(state.width);
    state.step = state.step === repeat ? entry : repeat;
    renderOrbit();
    save();
  });
  node('show-shift').addEventListener('click', () => {
    if (state.width < 12) return;
    state.step = 5;
    renderOrbit();
    node('step').focus();
    save();
  });
  node('study').addEventListener('change', event => {
    state.study = event.target.value;
    renderStudy();
    save();
  });
  node('family').addEventListener('change', event => {
    state.family = event.target.value;
    renderStrategy();
    save();
  });
  node('target').addEventListener('change', event => {
    state.target = event.target.value;
    renderPredecessors();
    save();
  });
  node('depth').addEventListener('input', event => {
    state.depth = Number(event.target.value);
    renderCone();
  });
  node('depth').addEventListener('change', save);
  node('block-width').addEventListener('change', event => {
    state.blockWidth = event.target.value;
    renderGridCoverage();
    save();
  });
  node('sweep-example').addEventListener('change', event => {
    state.sweepExample = event.target.value;
    renderDiscovery();
    save();
  });
  node('sweep-pair').addEventListener('change', event => {
    state.sweepPair = event.target.value;
    renderDiscovery();
    save();
  });
  node('grid-neighbour').addEventListener('click', () => {
    const id = node('grid-neighbour').dataset.design;
    if (!gridById.get(id)?.timing) return;
    state.gridId = id;
    renderExplorer('Loaded a measured configuration. ');
    node('grid-frontier').focus();
    save();
  });
  node('grid-frontier').addEventListener('click', () => {
    const row = gridById.get(state.gridId);
    if (!row.timing) return;
    state.cohort = row.timing.round;
    state.objectives = 'all';
    state.frontierOnly = false;
    state.paretoId = row.id;
    renderPareto();
    showTab('pareto', { focus: true });
    save();
  });
  node('point-open').addEventListener('click', () => {
    if (!gridById.has(state.paretoId)) return;
    state.gridId = state.paretoId;
    renderExplorer();
    showTab('explorer', { focus: true });
    save();
  });
  node('pareto-cohort').addEventListener('change', event => {
    state.cohort = event.target.value;
    state.objectives = 'all';
    state.paretoId = state.cohort === 'wide' ? openingDesign : cohorts[state.cohort].rows[0].id;
    renderPareto();
    save();
  });
  node('objectives').addEventListener('change', event => {
    state.objectives = event.target.value;
    renderPareto();
    save();
  });
  node('frontier-only').addEventListener('change', event => {
    state.frontierOnly = event.target.checked;
    renderPareto();
    save();
  });
  node('pareto-point').addEventListener('change', event => {
    state.paretoId = event.target.value;
    renderPareto();
    save();
  });
  node('pareto-chart').addEventListener('click', event => {
    const hit = event.target.closest('[data-select-points]');
    if (!hit) return;
    const ids = hit.dataset.selectPoints.split(',');
    state.paretoId = ids[(ids.indexOf(state.paretoId) + 1) % ids.length];
    renderPareto();
    save();
  });
  tablist.addEventListener('click', event => {
    const tab = event.target.closest('[role="tab"]');
    if (tab) showTab(tab.id.slice('lkwo-tab-'.length));
  });
  tablist.addEventListener('keydown', event => {
    const index = tabs.indexOf(state.tab);
    const destinations = {
      ArrowLeft: (index + tabs.length - 1) % tabs.length,
      ArrowRight: (index + 1) % tabs.length,
      Home: 0,
      End: tabs.length - 1
    };
    if (!Object.hasOwn(destinations, event.key)) return;
    event.preventDefault();
    showTab(tabs[destinations[event.key]], { focus: true });
  });
  window.addEventListener('hashchange', readRoute);
  new ResizeObserver(drawCells).observe(node('matrix').parentElement);
  new ResizeObserver(drawPareto).observe(node('pareto-chart'));
  links('grid-links', [
    ['Design and factors', sweepGuide + '#design-grid'],
    ['The 1,056 configurations (JSON)', dataLink, '']
  ], publicEdition);
  links('timing-links', [
    ['Timing evidence', sweepGuide + '#local-lean-replay', publicEdition],
    ['Raw samples (JSON)', dataLink, '']
  ]);
  restore();
  renderOrbit();
  renderStudy();
  renderStrategy();
  renderGridCoverage();
  renderDiscovery();
  buildGridControls();
  renderExplorer();
  renderPareto();
  tablist.hidden = false;
  readRoute();
}

loadOverview().catch(error => {
  console.error(error);
  loading.textContent = 'The interactive data could not load. Reload the page or use the technical reading links below.';
});
