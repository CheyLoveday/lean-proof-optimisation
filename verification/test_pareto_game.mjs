import { strict as assert } from 'node:assert';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { answersFor, missions, replayMissions } from '../docs/assets/pareto-game.js';

const publicRows = JSON.parse(readFileSync(new URL('../docs/data/interactive.json', import.meta.url))).publicRows;
const ids = (mission, rows) => answersFor(mission, rows).map(row => row.id);

test('published answers change with the comparator byte objective', () => {
  const expected = [
    ['baseline'], ['l3'], ['l0', 'l3'], ['mertens-l2-odd-half-succ-induction']
  ];
  for (const [i, mission] of missions.entries()) {
    assert.deepEqual(ids(mission, publicRows[mission.cohort]), expected[i]);
  }
});

test('replay budgets reverse both constrained choices on the same measured rows', () => {
  assert.deepEqual(ids(replayMissions[0], publicRows.sha), ['candidate']);
  assert.deepEqual(ids(replayMissions[3], publicRows.mertens), ['mertens-l2-odd-half-filter-cancellation']);
});

test('inclusive budgets, ties, missing costs and off-budget faster designs', () => {
  const rows = [
    {id:'at-budget', values:[4.5,10]}, {id:'also-minimal', values:[4.5,8]},
    {id:'over', values:[2,11]}, {id:'slower', values:[5,6]},
    {id:'missing-time', values:[null,2]}, {id:'missing-memory', values:[4]}
  ];
  assert.deepEqual(ids({axes:[0,1], limit:10}, rows), ['at-budget','also-minimal']);
  assert.deepEqual(ids({axes:[0,1], limit:1}, rows), []);
});

test('strict Pareto dominance preserves ties and considers only selected costs', () => {
  const rows = [
    {id:'a', values:[1,4,10]}, {id:'tie', values:[1,4,10]}, {id:'b', values:[2,5,1]},
    {id:'worse', values:[3,6,2]}, {id:'partial', values:[1,4,null]}
  ];
  assert.deepEqual(ids({axes:[0,1]}, rows), ['a','tie','partial']);
  assert.deepEqual(ids({axes:[0,1,2]}, rows), ['a','tie','b']);
});
