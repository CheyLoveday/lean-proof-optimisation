"""Independent finite controls for the site-zero Rule 110 pulse."""

from __future__ import annotations

import json


def require(condition, context):
    if not condition:
        raise ValueError(context)


def pulse(width):
    state = tuple(int(i % 4 != 3) for i in range(width))
    return (0,) + state[1:]


def step(row, rule=110):
    width = len(row)
    return tuple(
        (rule >> (4 * row[i - 1] + 2 * row[i] + row[(i + 1) % width])) & 1
        for i in range(width)
    )


def first_repeat(width, max_updates, rule=110):
    row = pulse(width)
    first_seen = {row: 0}
    timeline = [row]
    for time in range(1, max_updates + 1):
        row = step(row, rule)
        timeline.append(row)
        first = first_seen.get(row)
        if first is not None:
            return (first, time - first), timeline
        first_seen[row] = time
    raise ValueError(f"No repeat detected after {max_updates} updates on width {width}")


def word_starts(row, length):
    return sorted(
        i
        for i in range(len(row))
        if all(row[(i + k) % len(row)] == 0 for k in range(length))
    )


def main():
    expected_defects = ((0,), (-1, 1), (-1, 1, 2), (-2, -1, 2), (-3, -2, -1, 1, 3), (1, 3, 4))
    expected_pairs = ((-1,), (), (1, 2), (-3, -2, 1), (-3,), (3, 4))
    expected_triples = ((), (), (1,), (-3,), (), (3,))
    widths = [*range(4, 81, 4), 124, 256]
    summaries = []
    small_orbits = {}
    for width in widths:
        expected = {4: (1, 2), 8: (0, 16)}.get(width, (2, 3 * width // 2))
        (preperiod, period), timeline = first_repeat(width, expected[0] + expected[1])
        require((preperiod, period) == expected, (width, preperiod, period, expected))
        summaries.append(
            {"width": width, "preperiod": preperiod, "period": period, "updates": len(timeline) - 1}
        )
        if width < 12:
            small_orbits[str(width)] = ["".join(map(str, row)) for row in timeline]
            continue
        for time, row in enumerate(timeline[:6]):
            defects = [
                i for i in range(width) if row[i] != int((i - 2 * time) % 4 != 3)
            ]
            expected_sites = lambda sets: sorted(i % width for i in sets[time])
            require(defects == expected_sites(expected_defects), ("defects", width, time))
            require(word_starts(row, 2) == expected_sites(expected_pairs), ("00", width, time))
            require(word_starts(row, 3) == expected_sites(expected_triples), ("000", width, time))
    found_mutant, _ = first_repeat(12, 50, rule=238)
    require(found_mutant != (2, 18), "The rule-number mutation preserved the expected outcome")
    _, width_twelve = first_repeat(12, 20)
    require(width_twelve[2] != width_twelve[11], "The half-period mutation returned the wave")
    print(
        json.dumps(
            {
                "predicate": "first repeated exact cyclic row of the site-zero pulse",
                "rule": 110,
                "finite_controls": summaries,
                "small_orbits_in_site_order": small_orbits,
                "distinct_state_counts_include_transient": True,
                "local_checks": "At each tested width >= 12, compare defect sites and starts of 00 and 000 at times 0 through 5.",
                "rejected_mutations": {
                    "rule_238_on_width_12_observed_preperiod_period": found_mutant,
                    "width_12_time_11_as_return_to_time_2": True,
                },
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
