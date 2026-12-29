#!/usr/bin/env python3
"""Exact Rule 110 controls. Standard library only, no inputs from private repositories."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import log2
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TRUTH = tuple(map(int, '01110110'))
PAIRS = range(4)
PANEL_SHA256 = 'ce259ab58ff40dfbb1ec5cba66ba134f879a89b080281bb72413bb6ee98034e4'
ARMS = ('Moving', 'Halo', 'HaloCopy')
DEPTHS = (2, 4, 8)


def require_validation():
    if sys.version_info < (3, 10):
        raise SystemExit('Use Python 3.10 or later for the Rule 110 replay.')
    if not __debug__:
        raise SystemExit('Run the Rule 110 replay with assertions enabled (without python -O).')


def words(width):
    return product((0, 1), repeat=width)


def rule(left, centre, right):
    return TRUTH[4 * left + 2 * centre + right]


def step(row):
    return tuple(rule(row[i - 1], x, row[(i + 1) % len(row)]) for i, x in enumerate(row))


def packed_step(row, width):
    mask = (1 << width) - 1
    left = ((row << 1) & mask) | (row >> (width - 1))
    right = (row >> 1) | ((row & 1) << (width - 1))
    both = row & right
    return row ^ right ^ both ^ (left & both)


def digits(row, width):
    return tuple((row >> i) & 1 for i in range(width))


def compose(left, right):
    return tuple(
        tuple(sum(a * b for a, b in zip(row, col)) for col in zip(*right))
        for row in left
    )


def identity(size):
    return tuple(tuple(int(i == j) for j in range(size)) for i in range(size))


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def transfer(label, mismatch_weight=0):
    return tuple(tuple(
        (1 if rule(src >> 1, src & 1, dst & 1) == label else mismatch_weight)
        if (src & 1) == (dst >> 1) else 0 for dst in PAIRS
    ) for src in PAIRS)


def partition(target, mismatch_weight=0):
    factors = tuple(transfer(label, mismatch_weight) for label in (0, 1))
    matrix = identity(4)
    for label in target:
        matrix = compose(matrix, factors[label])
    return trace(matrix)


def image_counts(widths):
    """Count words by their whole Boolean relation, forgetting multiplicities."""
    transitions = tuple(tuple(sum(1 << j for j, v in enumerate(row) if v)
                              for row in transfer(label)) for label in (0, 1))
    actions = tuple(tuple(
        sum(1 << j for j in PAIRS if any(
            mask & (1 << i) and targets[i] & (1 << j) for i in PAIRS
        )) for mask in range(16)
    ) for targets in transitions)
    count = Counter({(1, 2, 4, 8): 1})
    totals = {}
    for width in range(1, max(widths) + 1):
        next_count = Counter()
        for relation, multiplicity in count.items():
            for action in actions:
                next_count[tuple(action[subset] for subset in relation)] += multiplicity
        count = next_count
        if width in widths:
            assert sum(count.values()) == 1 << width
            totals[width] = sum(m for relation, m in count.items()
                                if any(subset & (1 << i) for i, subset in enumerate(relation)))
    return totals


def support_inclusion_exclusion(width):
    """Independent backward automata, one for each intersection of seam conditions."""
    arcs = tuple((2 * a + b, 2 * b + c, rule(a, b, c)) for a, b, c in words(3))
    backward = tuple({
        mask: sum(1 << i for i in {src for src, dst, z in arcs
                                  if z == label and mask & (1 << dst)})
        for mask in range(16)
    } for label in (0, 1))
    support = 0
    for subset in range(1, 16):
        starts = tuple(1 << state for state in PAIRS if subset & (1 << state))
        count = Counter({starts: 1})
        for _ in range(width):
            next_count = Counter()
            for state, multiplicity in count.items():
                for move in backward:
                    previous = tuple(move[mask] for mask in state)
                    if all(previous):
                        next_count[previous] += multiplicity
            count = next_count
        intersection = sum(m for state, m in count.items()
                           if all(mask & start for mask, start in zip(state, starts)))
        support += (-1)**(len(starts) - 1) * intersection
    return support


def collision_counts(widths):
    """Tensor trace and independent closed-walk counts on paired overlap states."""
    a, b = transfer(0), transfer(1)
    states = tuple(product(PAIRS, repeat=2))
    tensor_sum = tuple(tuple(a[i][k] * a[j][l] + b[i][k] * b[j][l]
                             for k, l in states) for i, j in states)
    # Pair-symbol alphabet 00, 01, 10, 11. Append one symbol at a time.
    edges = []
    for previous, current in states:
        edges.append(tuple(
            4 * current + following for following in PAIRS
            if rule(previous >> 1, current >> 1, following >> 1)
            == rule(previous & 1, current & 1, following & 1)
        ))
    matrix = identity(16)
    counts = [list(row) for row in matrix]
    result = {}
    for width in range(1, max(widths) + 1):
        matrix = compose(matrix, tensor_sum)
        next_counts = [[0] * 16 for _ in states]
        for start, row in enumerate(counts):
            for state, count in enumerate(row):
                for following in edges[state]:
                    next_counts[start][following] += count
        counts = next_counts
        if width in widths:
            assert trace(matrix) == trace(counts)
            result[width] = trace(matrix)
    return result


def rotate(row, shift):
    cut = (-shift) % len(row)
    return row[cut:] + row[:cut]


def phase_data(width):
    seed = tuple(int(i % 4 != 3 and i != 0) for i in range(width))
    seed_number = sum(bit << i for i, bit in enumerate(seed))
    rows = [seed]
    for _ in range(5):
        seed_number = packed_step(seed_number, width)
        rows.append(step(rows[-1]))
        assert rows[-1] == digits(seed_number, width)
    assert rows[5] == rotate(rows[2], 2)
    phases = {(2 * t + 3 * s) % (3 * width): rotate(rows[t+2], s)
              for t in range(3) for s in range(width)}
    assert len(phases) == len(set(phases.values())) == 3 * width
    for q, row in phases.items():
        assert step(row) == phases[(q + 2) % (3 * width)]
        assert rotate(row, 1) == phases[(q + 3) % (3 * width)]
    marginals = tuple(sum(phases[(q + d) % (3 * width)][0] for q in phases)
                      for d in (0, 2, 3, 5))
    corners = tuple(sorted(q for q in phases if all(
        phases[(q + d) % (3 * width)][0] for d in (0, 2, 3, 5))))
    for a, b, c, d in words(4):
        assert bool(b and c and rule(a, b, c) and rule(b, c, d)) == ((a,b,c,d) == (0,1,1,0))
    # Explicit modulo reads include the three four-letter windows crossing the seam.
    exact_by_phase = tuple(sum(tuple(row[(i + j) % width] for j in (-1, 0, 1, 2))
                               == (0, 1, 1, 0) for i in range(width)) for row in rows[2:5])
    assert sum(exact_by_phase) == len(corners)
    return {'width': width, 'states': len(phases), 'marginal_counts': marginals,
            'joint_count': len(corners), 'joint_phase_labels': corners,
            'joint_by_temporal_phase': exact_by_phase,
            'observation_at_site_zero_by_q': ''.join(str(phases[q][0]) for q in range(3 * width)),
            'canonical_rows_times_0_to_5': [''.join(map(str, row)) for row in rows]}


def benchmark_records():
    require_validation()
    source = ROOT / 'evidence/measurements/recovered/r110-halo4-local.json'
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != PANEL_SHA256:
        raise SystemExit(f'SHA-256 mismatch for the archived Rule 110 panel: {source.name}')
    # The byte pin binds the six inputs, source and object identities, metric,
    # and every original observation, including fields omitted from the summary.
    return json.loads(raw)['records']


def benchmark():
    records = benchmark_records()
    assert len(records) == 36
    grouped = {}
    for depth in DEPTHS:
        rows = [r for r in records if r['depth'] == depth]
        inputs = {r['input'] for r in rows}
        assert len(inputs) == 2
        assert len(rows) == 12
        counts = {(r['input'], r['repeat'], r['arm']): r['callgrind_ir'] for r in rows}
        assert set(counts) == set(product(inputs, range(2), ARMS))
        assert all(r['input'] >> 32 == depth and r['outcome'] == 'measured' for r in rows)
        for packed_input, repeat in product(inputs, range(2)):
            halo = counts[packed_input, repeat, 'Halo']
            moving = counts[packed_input, repeat, 'Moving']
            assert halo > moving if depth == 2 else halo < moving
        means = {arm: Fraction(sum(r['callgrind_ir'] for r in rows if r['arm'] == arm), 4)
                 for arm in ARMS}
        grouped[depth] = {**{arm: str(m) for arm, m in means.items()},
                          'Halo_pct_change': 100 * float(means['Halo'] / means['Moving'] - 1)}
    moving_delta = Fraction(grouped[8]['Moving']) - Fraction(grouped[2]['Moving'])
    halo_delta = Fraction(grouped[8]['Halo']) - Fraction(grouped[2]['Halo'])
    return {'records': len(records), 'by_depth': grouped,
            'moving_ir_increase': str(moving_delta), 'halo_ir_increase': str(halo_delta),
            'increase_reduction_percent': 100 * float(1 - halo_delta / moving_delta)}


def run():
    require_validation()
    widths = (*range(1, 11), 256)
    support = image_counts(widths)
    collisions = collision_counts(widths)
    finite = {}
    for width in range(1, 11):
        rows = tuple(words(width))
        fibres = Counter(step(row) for row in rows)
        assert all(packed_step(x, width) == sum(bit << i for i, bit in enumerate(step(digits(x, width))))
                   for x in range(1 << width))
        assert all(partition(y) == fibres[y] for y in rows)
        assert len(fibres) == support[width] == support_inclusion_exclusion(width)
        assert sum(count**2 for count in fibres.values()) == collisions[width]
        finite[width] = {'support': len(fibres), 'collisions': collisions[width],
                         'fibre_size_histogram': dict(sorted(Counter(fibres.get(y, 0) for y in rows).items()))}
    assert support[256] == support_inclusion_exclusion(256)
    target = (0,) * 7 + (1,)
    assert partition(target) == 0
    open_width_eight = {tuple(rule(*row[i:i + 3]) for i in range(8)) for row in words(10)}
    open_all_cuts = {row for row in words(8)
                     if all(rotate(row, shift) in open_width_eight for shift in range(8))}
    single_word_avoidance = sum(all(rotate(row, shift)[:5] != (0, 1, 0, 1, 0)
                                    for shift in range(8)) for row in words(8))
    assert target in open_all_cuts and len(open_all_cuts) == 186 and single_word_avoidance == 206
    assert tuple(rule(*((0,) * 9 + (1,))[i:i+3]) for i in range(8)) == target
    weights = {}
    for y in ((0,) * 8, target):
        polynomial = Counter(sum(a != b for a, b in zip(y, step(x))) for x in words(8))
        for u in (Fraction(0), Fraction(1, 3), Fraction(1), Fraction(2)):
            expected = sum(count * u**d for d, count in polynomial.items())
            assert partition(y, u) == expected
            if u <= 1:
                assert polynomial[0] <= expected <= polynomial[0] + (256 - polynomial[0]) * u
        weights[''.join(map(str, y))] = dict(sorted(polynomial.items()))
    a, b = 0x2e8, 0x3e8
    extinction = [(a, b)]
    for _ in range(3):
        a, b = packed_step(a, 256), packed_step(b, 256)
        extinction.append((a, b))
    assert a == b == 0x3b7 and all(a != b for a, b in extinction[:-1])
    assert (22 ^ 26).bit_count() == 2
    assert packed_step(22, 256) == packed_step(26, 256) == 31
    for row in words(9):
        flip = row[:4] + (1 - row[4],) + row[5:]
        a, b = row, flip
        for _ in range(2):
            a = tuple(rule(*a[i:i + 3]) for i in range(len(a) - 2))
            b = tuple(rule(*b[i:i + 3]) for i in range(len(b) - 2))
            assert a != b
    phases = phase_data(256)
    assert phases['marginal_counts'] == (571,) * 4 and phases['joint_count'] == 2
    return {'widths_1_to_10': finite, 'width_256': {
        'support': support[256], 'support_fraction': support[256] / 2**256,
        'ordered_collisions': collisions[256], 'collision_entropy_bits': 512 - log2(collisions[256]),
    }, 'activity': phases, 'width_8_open_cut_overcover': len(open_all_cuts),
        'width_8_avoids_01010': single_word_avoidance, 'mismatch_polynomials_width_8': weights,
        'extinction_hex': [[hex(a), hex(b)] for a, b in extinction],
        'matched_historical_benchmark': benchmark()}


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
