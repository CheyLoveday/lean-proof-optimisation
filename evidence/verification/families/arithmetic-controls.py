"""Small exact controls for reader-facing mathematical boundaries.

These calculations exercise ordinary arithmetic with independent comparisons.
They do not compile, inspect or replay Lean.
"""

import json
from itertools import combinations, permutations, product
from math import factorial, isqrt, prod


def mobius(value):
    if not value:
        return 0
    factors = 0
    for p in range(2, isqrt(value) + 1):
        if value % p == 0:
            value //= p
            if value % p == 0:
                return 0
            factors += 1
    if value > 1:
        factors += 1
    return (-1) ** factors


def packed_partitions(bound, largest_part, radix):
    word = 1
    modulus = radix ** (bound + 1)
    for part in range(1, largest_part + 1):
        degree = part
        while degree <= bound:
            word = (word + word * radix ** degree) % modulus
            degree *= 2
    return [(word // radix ** m) % radix for m in range(bound + 1)]


def partition_counts(bound, largest_part):
    choices = [range(bound // p + 1) for p in range(1, largest_part + 1)]
    counts = [0] * (bound + 1)
    for multiplicities in product(*choices):
        weight = sum(p * j for p, j in enumerate(multiplicities, 1))
        if weight <= bound:
            counts[weight] += 1
    return counts


def permanent_by_injections(matrix):
    return sum(
        prod(row[col] for row, col in zip(matrix, columns))
        for columns in permutations(range(len(matrix[0])), len(matrix))
    )


def permanent_by_support(matrix, used=frozenset()):
    if not matrix:
        return 1
    row, *suffix = matrix
    return sum(
        value * permanent_by_support(suffix, used | {col})
        for col, value in enumerate(row)
        if value and col not in used
    )


def poly_separate(lcg, lcr, dividend, divisor):
    padded = divisor + (0,) * len(dividend)
    terms = [lcg * a - lcr * b for a, b in zip(dividend, padded)]
    first_nonzero = next((i for i, x in enumerate(terms) if x), len(terms))
    return terms[first_nonzero:]


def poly_fused(lcg, lcr, dividend, divisor):
    for i, a in enumerate(dividend):
        b = divisor[i] if i < len(divisor) else 0
        first = lcg * a - lcr * b
        if first:
            tail = dividend[i + 1 :]
            remaining = divisor[i + 1 :] + (0,) * len(tail)
            return [first] + [lcg * c - lcr * d for c, d in zip(tail, remaining)]
    return []


def main():
    for n in range(513):
        assert sum(mobius(k) for k in range(n + 1)) == sum(
            mobius(k) for k in range(n // 2 + 1, n + 1) if k % 2
        )
    residues = [r for r in range(7, 37) if all(r % p for p in (2, 3, 5))]
    assert residues == [7, 11, 13, 17, 19, 23, 29, 31]
    assert factorial(3) % 4 != 0
    assert all(
        (factorial(k - 1) % k == 0)
        == any(k % j == 0 for j in range(2, isqrt(k) + 1))
        for k in range(3, 101, 2)
    )
    for size in range(7):
        for points in combinations(range(6), size):
            word = sum(2 ** (2 * i) for i in points)
            assert word % 3 == len(points) % 3
    assert (1 + 4 + 16) % 3 == 0

    for entries in product(range(3), repeat=6):
        matrix = (entries[:3], entries[3:])
        assert permanent_by_injections(matrix) == permanent_by_support(matrix)
    hall_failure = ((1, 0), (1, 0))
    assert all(any(row) for row in hall_failure)
    assert permanent_by_injections(hall_failure) == 0

    for bound in range(13):
        for largest_part in range(bound + 1):
            safe_bound = prod(1 + bound // k for k in range(1, largest_part + 1))
            radix = 1 << safe_bound.bit_length()
            assert packed_partitions(bound, largest_part, radix) == partition_counts(
                bound, largest_part
            )
    assert packed_partitions(2, 2, 2) != partition_counts(2, 2)

    fib = [0, 1]
    for _ in range(128):
        fib.append(fib[-2] + fib[-1])
    for k in range(64):
        a, b = fib[k : k + 2]
        assert fib[2 * k + 1] == a * a + b * b
        assert fib[2 * k] == 2 * b * b - 3 * a * a - 2 * (-1) ** k
        assert 2 * b * b + (2 if k % 2 else 0) >= 3 * a * a + (0 if k % 2 else 2)

    words = [x for length in range(4) for x in product((-1, 0, 1), repeat=length)]
    for lcg, lcr, a, b in product((-1, 0, 1), (-1, 0, 1), words, words):
        assert poly_separate(lcg, lcr, a, b) == poly_fused(lcg, lcr, a, b)

    print(json.dumps({
        "scope": "ordinary exact arithmetic controls; no Lean execution",
        "mertens_n_0_to_512": 513,
        "wheel_offset_cases": 30,
        "odd_factorial_candidates": 49,
        "digit_sum_subsets": 64,
        "permanent_2x3_ternary_matrices": 729,
        "partition_bound_and_largest_part_pairs": 91,
        "fibonacci_cassini_indices": 64,
        "polynomial_list_and_scale_pairs": 9 * len(words) ** 2,
        "adverse_controls": [
            "oddness cannot be dropped from the predecessor-factorial composite rule: 4",
            "a modular digit sum can wrap: three selected positions modulo 3",
            "absence of an empty support row does not imply a nonzero permanent",
            "insufficient radix corrupts the degree-two partition count",
        ],
    }, indent=2))


if __name__ == "__main__":
    main()
