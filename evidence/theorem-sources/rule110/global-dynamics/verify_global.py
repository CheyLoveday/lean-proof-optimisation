#!/usr/bin/env python3
"""Independent finite controls for the universal Rule 110 global-dynamics proofs."""
from __future__ import annotations
import json

TABLE = (0, 1, 1, 1, 0, 1, 1, 0)


def cell(l, c, r):
    return TABLE[4 * l + 2 * c + r]


def step_values(row):
    return tuple(cell(row[i], row[i + 1], row[i + 2]) for i in range(len(row) - 2))


def at(row, t, i):
    values = tuple(row(j) for j in range(i - t, i + t + 1))
    for _ in range(t):
        values = step_values(values)
    return values[0]


def phase(i):
    return int(i % 4 != 3)


def flip_zero(row):
    return lambda i: 1 - row(i) if i == 0 else row(i)


def wave(i):
    return phase(i) ^ int(i in {-1, 1, 2})


def single(i):
    return int(i == 0)


def certificate_checks():
    defect = flip_zero(phase)
    checks = 0
    for i in range(-8, 9):
        assert at(phase, 1, i) == phase(i - 2)
        assert at(phase, 2, i) == phase(i)
        checks += 1
    for i in range(-4, 5):
        assert at(defect, 2, i) == wave(i)
        assert at(wave, 3, i) == wave(i - 2)
        checks += 1
    for t in range(33):
        left = 2 * (t // 3) + t % 3
        assert at(defect, t, left) != at(phase, t, left)
        assert at(single, t, -t) == 1
        assert at(lambda _ : 0, t, -t) == 0
        checks += 3
    return checks


def image_checks():
    available = set()
    for x in range(128):
        word = tuple((x >> i) & 1 for i in range(7))
        output = step_values(word)
        assert output != (0, 1, 0, 1, 0)
        available.add(output)
    assert len(available) == 31 and (0, 1, 0, 1, 0) not in available
    return {'seven_cell_inputs': 128, 'admissible_five_cell_outputs': len(available)}


def ring_cycle_checks():
    initial = [phase(i) ^ int(i == 0) for i in range(256)]
    ring_wave = [wave(i) ^ int(i == 255) for i in range(256)]
    states = [initial]
    for _ in range(386):
        previous = states[-1]
        states.append([cell(previous[(i - 1) % 256], previous[i],
                            previous[(i + 1) % 256]) for i in range(256)])
    returns = [t for t in range(1, 385) if states[t + 2] == ring_wave]
    return {
        'cells': 256, 'simulated_steps': 386,
        'entry_at_two': states[2] == ring_wave,
        'return_at_386': states[386] == ring_wave,
        'expected_preperiod_return_failures': [
            k for k in range(2) if states[k + 384] != states[k]],
        'positive_wave_returns': returns,
        'excluded_short_returns': 383,
    }


def forbidden_family_checks():
    states = ((0, 0), (0, 1), (1, 0), (1, 1))
    def paths(source, word):
        current = {(source if isinstance(source, int) else 2*source[0]+source[1]): 1}
        for symbol in word:
            following = {}
            for state, multiplicity in current.items():
                a, b = state // 2, state % 2
                for c in (0, 1):
                    if cell(a, b, c) == symbol:
                        following[2*b+c] = following.get(2*b+c, 0) + multiplicity
            current = following
        return current
    for q in states:
        for c in (0, 1):
            # Label zero is an allowed value, not absence of a transition.
            assert (2*q[1]+c in paths(q, (c,))) == (cell(*q, c) == c)
    for k in range(1, 8):
        word = (0, 1) + (0,)*k + (1, 0)
        assert all(paths(source, word) == {} for source in range(4))
        for width in range(k + 4, k + 7):
            for n in range(1 << width):
                bits = [(n >> i) & 1 for i in range(width)]
                cells = tuple(cell(bits[(i-1) % width], bits[i], bits[(i+1) % width])
                              for i in range(width))
                assert all(tuple(cells[(i+j) % width] for j in range(len(word))) != word
                           for i in range(width))
    def trace_and_direct_count(output):
        trace = sum(paths(start, output).get(start, 0) for start in range(4))
        n = len(output)
        direct = 0
        for x in range(1 << n):
            bits = [(x >> i) & 1 for i in range(n)]
            encoded = tuple(cell(bits[(i-1) % n], bits[i], bits[(i+1) % n])
                            for i in range(n))
            direct += int(encoded == output)
        assert trace == direct, (output, trace, direct)
        return direct
    return {
        'families_excluded': 7, 'cyclic_window_violations': 0,
        'width_one_zero_predecessors': trace_and_direct_count((0,)),
        'width_two_zero_predecessors': trace_and_direct_count((0, 0)),
        'width_two_one_predecessors': trace_and_direct_count((1, 1)),
        'scope': 'finite path and cyclic-window controls, not the weighted trace theorem',
    }


def run():
    return {
        'schema': 'lkc-r110-global-dynamics-finite-controls-v1',
        'status': 'pass', 'universal_claim': False,
        'travelling_and_endpoint_checks': certificate_checks(),
        'image_language': image_checks(),
        'ring_cycle': ring_cycle_checks(),
        'forbidden_family': forbidden_family_checks(),
        'note': 'Exact finite controls only. Universal statements are separately Lean-kernel checked.',
    }


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
