// The board displays the positive-index convention used in the prime-window proof.
const rounds = [
  { p: 2, n: 6, title: 'Start by doubling', prompt: 'Pair each odd index with its double whenever both fit on the board.' },
  { p: 2, n: 10, title: 'A zero can survive', prompt: 'An index with weight zero still belongs in the window if it meets both conditions.' },
  { p: 3, n: 8, title: 'Try another prime', prompt: 'Now pair each index indivisible by three with its triple, if that triple fits.' },
  { p: 4, n: 4, title: 'Test a composite multiplier', prompt: 'Use the same window rule with four. Once you identify the window, compare its sum with the full sum.' }
];

function weight(k) {
  let sign = 1;
  for (let divisor = 2; divisor * divisor <= k; divisor++) {
    if (k % divisor !== 0) continue;
    k /= divisor;
    if (k % divisor === 0) return 0;
    sign = -sign;
  }
  return k === 1 ? sign : -sign;
}

const signed = n => n > 0 ? '+' + n : String(n).replace('-', '−');

export function mount(root) {
  root.innerHTML = `
    <p>The Mertens sum adds the Möbius weights of the indices from 1 through n. Which terms can you remove without changing the total?</p>
    <div class="game-board">
      <div class="game-note"><p class="game-round"></p><h3></h3><p data-prompt></p></div>
      <p data-rule></p>
      <fieldset class="game-index-field"><legend>Choose every surviving index</legend>
        <p class="game-note">The large number is the index. The weight μ underneath is its contribution to the sum.</p>
        <div class="game-indices"></div>
      </fieldset>
      <div class="game-actions">
        <button type="button" class="btn btn-primary" data-check>Check my window</button>
        <button type="button" class="btn" data-hint>Hint</button>
        <button type="button" class="btn btn-primary" data-next hidden></button>
      </div>
      <p class="game-feedback" role="status" aria-atomic="true"></p>
      <details class="game-source"><summary>Weights, proof and worked example</summary><p>The weight of 1 is +1. A multiple of a prime square has weight 0. Every other index has weight −1 for an odd number of prime factors, and +1 for an even number.</p><p>For every prime p and endpoint n, the full Mertens sum equals the sum over the window. The board lets you inspect four finite instances. <a href="https://github.com/CheyLoveday/lean-proof-optimisation/blob/main/theorems/number-theory/PRIME-WINDOW.md">Read the pairing proof and its counterexamples</a>.</p></details>
    </div>`;
  const find = selector => root.querySelector(selector);
  const grid = find('.game-indices');
  const check = find('[data-check]');
  const next = find('[data-next]');
  const hint = find('[data-hint]');
  const feedback = find('.game-feedback');
  const selected = new Set();
  let current = 0;
  let solved = false;
  let cells = [];

  function draw(focus = false) {
    const { p, n, title, prompt } = rounds[current];
    selected.clear();
    solved = false;
    cells = Array.from({ length: n }, (_, i) => i + 1);
    find('.game-round').textContent = 'Round ' + (current + 1) + ' of ' + rounds.length;
    find('h3').textContent = title;
    find('[data-prompt]').textContent = prompt;
    find('[data-rule]').textContent = 'Keep k when ' + p + ' does not divide k and ' + p + ' × k is greater than ' + n + '.';
    grid.replaceChildren(...cells.map(k => {
      const button = document.createElement('button');
      button.type = 'button';
      button.className = 'game-index';
      button.dataset.index = String(k);
      button.setAttribute('aria-pressed', 'false');
      button.setAttribute('aria-label', 'Index ' + k + ', weight ' + weight(k));
      const label = document.createElement('strong');
      label.textContent = k;
      const w = document.createElement('small');
      w.textContent = 'μ ' + signed(weight(k));
      button.append(label, w);
      return button;
    }));
    feedback.textContent = '';
    next.hidden = true;
    check.hidden = false;
    hint.hidden = false;
    if (focus) { grid.firstElementChild.focus(); }
  }

  grid.addEventListener('click', event => {
    const button = event.target.closest('button[data-index]');
    if (!button || solved) return;
    const k = Number(button.dataset.index);
    if (selected.has(k)) selected.delete(k);
    else selected.add(k);
    button.setAttribute('aria-pressed', String(selected.has(k)));
    feedback.textContent = '';
  });
  hint.addEventListener('click', () => {
    const { p, n } = rounds[current];
    const last = Math.floor(n / p);
    feedback.textContent = 'First cross out multiples of ' + p + '. For each remaining k up to ' + last +
      ', its partner ' + p + ' × k is still on the board. Look above ' + last + ' for the surviving indices.';
  });
  check.addEventListener('click', () => {
    const { p, n } = rounds[current];
    const survives = k => k % p !== 0 && p * k > n;
    const extra = cells.find(k => selected.has(k) && !survives(k));
    const missing = cells.find(k => !selected.has(k) && survives(k));
    if (extra !== undefined) {
      feedback.textContent = extra % p === 0 ? 'Take another look at ' + extra + '. It is a multiple of ' + p + ', so it falls outside this window.'
        : 'Take another look at ' + extra + '. Its partner ' + p * extra + ' is inside the board, including the endpoint ' + n + '.';
      return;
    }
    if (missing !== undefined) {
      feedback.textContent = 'One index is still missing. ' + missing + ' is indivisible by ' + p + ' and its partner ' + p * missing + ' lies past ' + n + '.';
      return;
    }
    solved = true;
    for (const b of grid.children) b.disabled = true;
    const kept = cells.filter(survives);
    const total = indices => indices.reduce((sum, k) => sum + weight(k), 0);
    const result = 'The window keeps ' + kept.join(', ') + '. Its sum is ' + signed(total(kept)) + '. The full sum is ' + signed(total(cells)) + '. ';
    const pairs = cells.filter(k => k % p !== 0 && p * k <= n)
      .map(k => '(' + k + ', ' + (p * k) + ')').join(', ');
    const zero = kept.find(k => weight(k) === 0);
    const reason = p === 4
      ? 'The proposed pair (1, 4) contributes +1 and 0. It fails to cancel. This is a counterexample to extending the identity to every multiplier.'
      : 'The pairs ' + pairs + ' cancel.' + (zero === undefined ? '' : ' Index ' + zero + ' stays in the window even though it contributes zero.');
    feedback.textContent = result + reason;
    check.hidden = hint.hidden = true;
    next.hidden = false;
    next.textContent = current + 1 === rounds.length ? 'Play again' : 'Next round';
    next.focus();
  });
  next.addEventListener('click', () => { current = (current + 1) % rounds.length; draw(true); });
  draw();
}
