"""Exact finite controls for the prime-window and additive-weight statements."""

import json


def mobius_table(limit):
    # Independent divisor recurrence: sum_{d | n} mu(d) = 0 for n > 1.
    mu = [0, 1] + [0] * (limit - 1)
    for divisor in range(1, limit + 1):
        for multiple in range(2 * divisor, limit + 1, divisor):
            mu[multiple] -= mu[divisor]
    return mu


def window(weights, n, p):
    return sum(weights[k] for k in range(1, n + 1) if k % p and p * k > n)


def main():
    limit = 240
    mu = mobius_table(limit)
    primes = [p for p in range(2, 30) if all(p % d for d in range(2, p))]
    for p in primes:
        for n in range(limit + 1):
            assert sum(mu[1:n + 1]) == window(mu, n, p), (p, n)

    bases = range(2, 10)
    for p in bases:
        weights = [0]
        for k in range(1, limit + 1):
            if k % p:
                weights.append(k % 9 - 4)
            elif (k // p) % p:
                weights.append(-((k // p) % 9 - 4))
            else:
                weights.append(0)
        for n in range(limit + 1):
            assert sum(weights[1:n + 1]) == window(weights, n, p), (p, n)

    # Compare actual values on both sides for three invalid changes.
    composite = {"p": 4, "n": 4, "sum": sum(mu[1:5]), "window": window(mu, 4, 4)}
    assert composite["sum"] == -1 and composite["window"] == -2

    inclusive = sum(mu[k] for k in range(1, 3) if k % 2 and 2 * k >= 2)
    endpoint = {"p": 2, "n": 2, "sum": sum(mu[1:3]), "non_strict_window": inclusive}
    assert endpoint["sum"] == 0 and endpoint["non_strict_window"] == 1

    dropped_pair = [0, 1, 1]
    dropped_zero = [0, 0, 0, 0, 1]
    assert sum(dropped_pair[1:]) == 2 and window(dropped_pair, 2, 2) == 0
    assert sum(dropped_zero[1:]) == 1 and window(dropped_zero, 4, 2) == 0

    print(json.dumps({
        "range_n_inclusive": [0, limit],
        "mobius_primes": primes,
        "mobius_cases": len(primes) * (limit + 1),
        "constructed_weight_bases": list(bases),
        "weight_cases": len(bases) * (limit + 1),
        "adverse_controls": {
            "composite_mobius_factor": composite,
            "non_strict_endpoint": endpoint,
            "missing_pair_law": {"p": 2, "n": 2, "sum": 2, "window": 0},
            "missing_square_vanishing": {"p": 2, "n": 4, "sum": 1, "window": 0},
        },
        "scope": "Exact finite controls using a divisor recurrence for mu and integer weights.",
    }, indent=2))


if __name__ == "__main__":
    main()
