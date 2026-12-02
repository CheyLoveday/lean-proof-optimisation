// Wolfram's rule number encodes the outputs for triples 000 through 111.
export function localBit(left, centre, right) {
  return (110 >> (4 * left + 2 * centre + right)) & 1;
}

export function nextRow(row) {
  const n = row.length;
  return row.map((bit, i) => localBit(row[(i + n - 1) % n], bit, row[(i + 1) % n]));
}

// One count per starting pair, in the order 00, 01, 10, 11.
// The empty word has four length-zero walks, including when the ring is empty.
export function returnCounts(target) {
  return [0, 1, 2, 3].map(start => {
    let counts = [0, 0, 0, 0];
    counts[start] = 1;
    for (const bit of target) {
      const next = [0, 0, 0, 0];
      for (let pair = 0; pair < 4; pair++) {
        const centre = pair % 2;
        for (const right of [0, 1]) {
          if (localBit(Math.floor(pair / 2), centre, right) === Number(bit)) {
            next[2 * centre + right] += counts[pair];
          }
        }
      }
      counts = next;
    }
    return counts[start];
  });
}

const targets = ['011', '1111', '01010', '00001', '0011110'];

function predecessors(target) {
  const words = [];
  for (let i = 0; i < 2 ** target.length; i++) {
    const word = i.toString(2).padStart(target.length, '0');
    if (nextRow(Array.from(word, Number)).join('') === target) words.push(word);
  }
  return words;
}

function bitDifference(row, word) {
  return row.reduce((count, bit, i) => count + Number(bit !== Number(word[i])), 0);
}

export function mount(root) {
  root.innerHTML = `
    <p>Flip the cells in an earlier row until one Rule 110 update gives the target. Sites are numbered from 0 on the left. The last site is site 0’s left neighbour. Some targets have no earlier row.</p>
    <details class="game-note">
      <summary>How to update a cell</summary>
      <p>Read the left, centre and right bits of the earlier row. The new centre is 0 for triples 000, 100 and 111. Every other triple gives 1. All cells update together.</p>
    </details>
    <p class="game-round" tabindex="-1" data-round></p>
    <div class="game-board">
      <div><strong>Target row</strong><div class="game-cells" data-target></div></div>
      <div><strong>Your earlier row</strong><div class="game-cells" data-editor role="group" aria-label="Edit your earlier row"></div></div>
      <div><strong>After one update</strong><div class="game-cells" data-output></div></div>
    </div>
    <div class="game-actions">
      <button type="button" class="btn btn-primary" data-check>Check my row</button>
      <button type="button" class="btn" data-none>No predecessor</button>
      <button type="button" class="btn" data-hint>Hint</button>
    </div>
    <p class="game-feedback" role="status" data-feedback></p>
    <button type="button" class="btn btn-primary" data-next hidden>Next target</button>
    <p class="game-source"><a href="https://github.com/CheyLoveday/lean-proof-optimisation/blob/main/theorems/rule110/README.md#labelled-paths-and-weighted-predecessor-counts">Read the proof of the closed-path counting theorem</a></p>`;
  const find = name => root.querySelector('[data-' + name + ']');
  const feedback = find('feedback');
  let round = 0;
  let lap = 0;
  let target, row, solutions, counts, solved;

  function staticRow(container, bits, label) {
    container.replaceChildren(...Array.from(bits, value => {
      const bit = document.createElement('span');
      bit.className = 'game-bit';
      bit.dataset.value = value;
      bit.textContent = value;
      bit.setAttribute('aria-hidden', 'true');
      return bit;
    }));
    container.setAttribute('role', 'img');
    container.setAttribute('aria-label', label + ' ' + bits);
  }

  function drawOutput() {
    staticRow(find('output'), nextRow(row).join(''), 'Updated row');
  }

  function startRound(moveFocus) {
    const initial = targets[round];
    const shift = lap % initial.length;
    target = initial.slice(shift) + initial.slice(0, shift);
    solutions = predecessors(target);
    counts = returnCounts(target);
    row = Array(target.length).fill(0);
    solved = false;
    root.style.setProperty('--game-width', String(target.length));
    find('round').textContent = 'Round ' + (round + 1) + ' of ' + targets.length + ' · ' + target.length + ' cells';
    staticRow(find('target'), target, 'Target row');
    find('editor').replaceChildren(...row.map((value, i) => {
      const button = document.createElement('button');
      button.type = 'button';
      button.className = 'game-bit';
      button.textContent = value;
      button.setAttribute('aria-label', 'Site ' + i);
      button.setAttribute('aria-pressed', 'false');
      button.addEventListener('click', () => {
        row[i] = 1 - row[i];
        button.textContent = row[i];
        button.setAttribute('aria-pressed', String(Boolean(row[i])));
        drawOutput();
        feedback.textContent = '';
      });
      return button;
    }));
    drawOutput();
    feedback.textContent = '';
    find('next').hidden = true;
    find('check').disabled = find('none').disabled = find('hint').disabled = false;
    if (moveFocus) find('round').focus();
  }

  function finish(message) {
    solved = true;
    feedback.textContent = message;
    for (const button of find('editor').children) button.disabled = true;
    find('check').disabled = find('none').disabled = find('hint').disabled = true;
    const next = find('next');
    next.textContent = round + 1 === targets.length ? 'Play again' : 'Next target';
    next.hidden = false;
    next.focus();
  }

  function forbiddenStart() {
    // The five-cell window may cross the cut after a replay rotation.
    return (target + target.slice(0, 4)).indexOf('01010');
  }

  find('check').addEventListener('click', () => {
    if (solved) return;
    const output = nextRow(row);
    const i = output.findIndex((bit, site) => bit !== Number(target[site]));
    if (i !== -1) {
      const n = row.length;
      const triple = '' + row[(i + n - 1) % n] + row[i] + row[(i + 1) % n];
      feedback.textContent = 'At site ' + i + ', ' + triple + ' gives ' + output[i] + '. The target needs ' + target[i] + '.';
      return;
    }
    const paths = counts.reduce((a, b) => a + b, 0);
    const countText = paths === 1 ? 'Exactly one indexed earlier row works.' : 'There are ' + paths + ' indexed earlier rows. Any one wins.';
    const firstPair = '' + row.at(-1) + row[0];
    finish('Solved. ' + row.join('') + ' gives ' + target + '. Read its overlapping cell pairs around the ring and you return to ' + firstPair + ', the pair where you started. ' + countText);
  });

  find('none').addEventListener('click', () => {
    if (solved) return;
    if (solutions.length) {
      feedback.textContent = 'A predecessor exists. Try flipping a cell, or ask for a hint.';
      return;
    }
    const start = forbiddenStart();
    if (start >= 0) {
      finish('Solved. Read from site ' + start + ' around the ring and you meet 01010. After the first three labels, 010, the only possible pair is 00. The next 1 leads to 01, which has no edge labelled 0. Extra zeros in the middle keep the pair at 00, giving the whole forbidden family 01 followed by one or more zeros, then 10.');
    } else {
      finish('Solved. You can follow these labels along an open path, but every possible path ends at a different pair from where it began. None closes around the ring. Checking all ' + 2 ** target.length + ' earlier rows also gives zero matches.');
    }
  });

  find('hint').addEventListener('click', () => {
    if (solved) return;
    if (!solutions.length) {
      const start = forbiddenStart();
      feedback.textContent = start >= 0
        ? 'Start reading at site ' + start + '. For a predecessor to exist, overlapping pairs must follow every output label. The prefix 010 leaves just one possible pair, 00. Can it emit the remaining 10?'
        : 'Try the four possible starting pairs 00, 01, 10 and 11. A pair ab can move to bc if triple abc produces the next target bit. The last pair must equal the starting pair.';
      return;
    }
    const closest = solutions.reduce((best, word) => bitDifference(row, word) < bitDifference(row, best) ? word : best);
    const distance = bitDifference(row, closest);
    const i = row.findIndex((bit, site) => bit !== Number(closest[site]));
    feedback.textContent = i === -1
      ? 'Your update matches every target cell. Check your row to finish.'
      : 'One valid earlier row is ' + distance + ' flip' + (distance === 1 ? '' : 's') + ' away. For that solution, set site ' + i + ' to ' + closest[i] + '.';
  });

  find('next').addEventListener('click', () => {
    round = (round + 1) % targets.length;
    if (round === 0) lap++;
    startRound(true);
  });
  startRound(false);
}
