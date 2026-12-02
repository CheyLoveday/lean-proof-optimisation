// Each task uses one recorded cohort. Indices address the source row's native units.
const sources = {
  sha: {
    measures: ['Median instructions', 'Full correctness export'],
    units: ['Ir', 'B'],
    scope: 'One four-step SHA-256 target. Ir counts instruction references. The median comes from two local Callgrind replays per version.',
    record: 'evidence/measurements/sha256-replay.json'
  },
  permanent: {
    measures: ['Total replay time', 'Peak replay memory', 'Full comparator export'],
    units: ['ns', 'KiB', 'B'],
    scope: 'Each program ran the same 15 Permanent cases once. Time is their sum. Memory is the highest peak on any case.',
    record: 'evidence/measurements/recovered/permanent-threeway.json'
  },
  mertens: {
    measures: ['Summed instructions', 'Peak replay memory', 'Largest target export'],
    units: ['Ir', 'KiB', 'B'],
    scope: 'Six matched Mertens inputs. Instructions sum six local Callgrind counts. Memory is the highest native replay peak.',
    record: 'evidence/measurements/recovered/mertens-fourway.json'
  }
};

export const missions = [
  {
    cohort: 'sha', title: 'Fit the proof in the archive',
    task: 'Pick the design with the fewest recorded replay instructions that fits the archive.',
    axes: [0, 1], limit: 1_400_000,
    lesson: 'Direct traversal saved instructions on this target. Keeping the list produced the smaller proof export.'
  },
  {
    cohort: 'permanent', title: 'Find the replay frontier',
    task: 'Select every design on the frontier for replay time and memory. A design falls off if another uses no more of either resource and less of at least one.',
    axes: [0, 1],
    lesson: 'Restricting the search to supported entries at every size gave both the lowest total time and the lowest peak memory in these runs.'
  },
  {
    cohort: 'permanent', title: 'Now count the exported bytes',
    task: 'The same three programs also export a file for the comparator. Select every design on the frontier when time, memory and file size all matter.',
    axes: [0, 1, 2],
    lesson: 'The reference returns to the frontier because its comparator export is the smallest. Restricting support only at size 16 still costs more on all three resources than restricting it at every size.'
  },
  {
    cohort: 'mertens', title: 'Read a close finish',
    task: 'Of the designs that fit in memory, pick the one with the fewest recorded instruction references.',
    axes: [0, 1], limit: 130_000,
    lesson: 'Both odd-tail programs fit. The induction version recorded fewer instructions, but the gap was smaller than the variation seen when the same export was replayed. These readings cannot establish a repeatable speed advantage.'
  }
];

// A second play changes the two budgets while keeping the underlying observations fixed.
export const replayMissions = missions.map(mission => {
  if (mission.cohort === 'sha') return {...mission, limit: 1_500_000};
  if (mission.cohort === 'mertens') return {
    ...mission, limit: 128_500,
    lesson: 'Filtering the odd tail fits this tighter memory budget. The induction version used 276 KiB more peak memory than the filter in these six replays.'
  };
  return mission;
});

function usable(row, axes) {
  return axes.every(i => Number.isFinite(row.values[i]) && row.values[i] >= 0);
}

function dominates(left, right, axes) {
  return axes.every(i => left.values[i] <= right.values[i]) &&
    axes.some(i => left.values[i] < right.values[i]);
}

export function answersFor(mission, rows) {
  const usableRows = rows.filter(row => usable(row, mission.axes));
  if (mission.limit !== undefined) {
    const [objective, budget] = mission.axes;
    const fits = usableRows.filter(row => row.values[budget] <= mission.limit);
    const best = Math.min(...fits.map(row => row.values[objective]));
    return fits.filter(row => row.values[objective] === best);
  }
  return usableRows.filter(row => !usableRows.some(other => dominates(other, row, mission.axes)));
}

const format = new Intl.NumberFormat('en-GB', {maximumFractionDigits: 9});
function cost(value, unit) {
  if (!Number.isFinite(value)) return 'Unmeasured';
  return unit === 'ns' ? format.format(value / 1e9) + ' s' : format.format(value) + ' ' + unit;
}

function explainMiss(mission, rows, picked, winners) {
  const source = sources[mission.cohort];
  if (mission.limit !== undefined) {
    const row = picked[0];
    const [objective, budget] = mission.axes;
    if (row.values[budget] > mission.limit) {
      return row.label + ' exceeds the limit by ' + cost(row.values[budget] - mission.limit, source.units[budget]) + '. Try a design within budget.';
    }
    return row.label + ' fits. Another design within budget recorded ' +
      cost(row.values[objective] - winners[0].values[objective], source.units[objective]) + ' fewer instruction references.';
  }
  const off = picked.find(row => !winners.includes(row));
  if (off) {
    const better = rows.find(row => usable(row, mission.axes) && dominates(row, off, mission.axes));
    return better.label + ' did at least as well as ' + off.label + ' on every selected resource and better on ' +
      mission.axes.filter(i => better.values[i] < off.values[i]).map(i => source.measures[i].toLowerCase()).join(', ') +
      '. Reconsider ' + off.label + '.';
  }
  return 'Each selected design is on the frontier. At least one more survives the comparison. Look for a design that saves one resource while costing more of another.';
}

function el(tag, text, className) {
  const element = document.createElement(tag);
  if (text !== undefined) element.textContent = text;
  if (className) element.className = className;
  return element;
}

export function mount(root, data) {
  let rounds = missions;
  let round = 0;
  let firstTries = 0;

  function showRound(focus = false) {
    const mission = rounds[round];
    const source = sources[mission.cohort];
    const rows = data.publicRows[mission.cohort];
    const winners = answersFor(mission, rows);
    const withinBudget = mission.limit !== undefined;
    const heading = el('h3', mission.title);
    heading.tabIndex = -1;
    const board = el('div', undefined, 'game-board');
    const progress = el('p', 'Round ' + (round + 1) + ' of ' + missions.length + ' · ' +
      ({sha:'SHA-256', permanent:'Permanent', mertens:'Mertens'})[mission.cohort], 'game-round');
    board.append(progress, heading, el('p', mission.task));
    if (withinBudget) {
      const metric = mission.axes[1];
      board.append(el('strong', source.measures[metric] + ' limit · ' + cost(mission.limit, source.units[metric]), 'game-budget'));
    }
    board.append(el('p', source.scope, 'game-note'));

    const fieldset = el('fieldset', undefined, 'game-candidates');
    fieldset.append(el('legend', withinBudget ? 'Choose one design' : 'Choose all frontier designs'));
    const choices = [];
    for (const row of rows) {
      const label = el('label', undefined, 'game-choice');
      const input = el('input');
      input.type = withinBudget ? 'radio' : 'checkbox';
      input.name = 'resource-choice';
      input.value = row.id;
      input.disabled = !usable(row, mission.axes);
      const description = el('span', undefined, 'game-choice-body');
      description.append(el('strong', row.label));
      for (const i of mission.axes) {
        description.append(el('span', source.measures[i] + ' · ' + cost(row.values[i], source.units[i])));
      }
      label.append(input, description);
      fieldset.append(label);
      choices.push({input, row});
    }
    const feedback = el('p', '', 'game-feedback');
    feedback.setAttribute('role', 'status');
    fieldset.addEventListener('change', () => { feedback.textContent = ''; });
    const action = el('button', 'Check choice', 'btn btn-primary');
    action.type = 'button';
    const actions = el('div', undefined, 'game-actions');
    actions.append(action);
    const link = el('a', 'Inspect the ' + ({sha:'SHA-256 replay', permanent:'Permanent comparison', mertens:'Mertens comparison'})[mission.cohort] + ' record');
    link.href = 'https://github.com/CheyLoveday/lean-proof-optimisation/blob/main/' + source.record;
    const evidence = el('p', undefined, 'game-source');
    evidence.append(link);
    board.append(fieldset, actions, feedback, evidence);
    root.replaceChildren(board);
    if (focus) heading.focus();

    let attempts = 0;
    let solved = false;
    action.addEventListener('click', () => {
      if (solved) {
        round = (round + 1) % missions.length;
        if (round === 0) {
          firstTries = 0;
          rounds = rounds === missions ? replayMissions : missions;
        }
        showRound(true);
        return;
      }
      const picked = choices.filter(choice => choice.input.checked).map(choice => choice.row);
      if (!picked.length) {
        feedback.textContent = withinBudget ? 'Choose a design to compare.' : 'Choose the designs you think are on the frontier.';
        return;
      }
      attempts++;
      const correct = picked.every(row => winners.includes(row)) &&
        (withinBudget || picked.length === winners.length);
      if (!correct) {
        feedback.textContent = explainMiss(mission, rows, picked, winners);
        return;
      }
      solved = true;
      if (attempts === 1) firstTries++;
      fieldset.disabled = true;
      const lastRound = round === missions.length - 1;
      action.textContent = lastRound ? 'Play again with different budgets' : 'Next round';
      feedback.textContent = 'Correct. ' + mission.lesson + (lastRound ?
        ' You solved all ' + missions.length + ' rounds, ' + firstTries + ' on your first choice.' : '');
    });
  }

  showRound();
}
