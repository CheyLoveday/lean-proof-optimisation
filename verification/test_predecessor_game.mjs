// Run with node --test verification/test_predecessor_game.mjs (Node 22+).
import test from 'node:test';
import assert from 'node:assert/strict';
import { localBit, nextRow, returnCounts } from '../docs/assets/predecessor-game.js';

function spec(left, centre, right) {
  // Locked Spec.lean defines (centre OR right) XOR (left AND centre AND right).
  return (centre | right) ^ (left & centre & right);
}

test('local rule decodes the locked truth table and both Lean edge masks', () => {
  const masks = [0, 0];
  for (const l of [0, 1]) for (const c of [0, 1]) for (const r of [0, 1]) {
    const label = localBit(l, c, r);
    assert.equal(label, spec(l, c, r));
    const i = 2 * l + c, j = 2 * c + r;
    masks[label] |= 1 << (4 * i + j);
  }
  assert.deepEqual(masks, [0x8101, 0x42c2]);
});

test('direct update and closed-walk counts agree for every indexed row through width eight', () => {
  const images = [1, 2, 5, 10, 22, 41, 79, 154];
  for (let n = 1; n <= 8; n++) {
    const fibres = new Map();
    const word = i => i.toString(2).padStart(n, '0');
    for (let i = 0; i < 2 ** n; i++) {
      const row = Array.from(word(i), Number);
      const padded = [row.at(-1), ...row, row[0]];
      const output = row.map((_, j) => spec(...padded.slice(j, j + 3)));
      assert.deepEqual(nextRow(row), output);
      const key = output.join('');
      if (!fibres.has(key)) fibres.set(key, [0, 0, 0, 0]);
      fibres.get(key)[2 * row.at(-1) + row[0]]++;
    }
    assert.equal(fibres.size, images[n - 1]);
    for (let i = 0; i < 2 ** n; i++) {
      assert.deepEqual(returnCounts(word(i)), fibres.get(word(i)) || [0, 0, 0, 0]);
    }
  }
  // At width zero there is one empty earlier row but four empty graph walks.
  assert.deepEqual(nextRow([]), []);
  assert.deepEqual(returnCounts(''), [1, 1, 1, 1]);
});

test('each puzzle and cyclic rotation preserves its exact number of earlier rows', () => {
  for (const [target, count] of [['011', 1], ['1111', 2], ['01010', 0], ['00001', 0], ['0011110', 1]]) {
    for (let i = 0; i < target.length; i++) {
      const rotated = target.slice(i) + target.slice(0, i);
      assert.equal(returnCounts(rotated).reduce((a, b) => a + b, 0), count);
    }
  }
});
