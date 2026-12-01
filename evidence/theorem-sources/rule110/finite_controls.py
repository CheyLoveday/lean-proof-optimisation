"""Reproduce bounded mathematical controls from the locked Rule 110 truth table."""

import json
from itertools import product


def cell(a, b, c):
    return (110 >> (4 * a + 2 * b + c)) & 1


def update_line_segment(segment):
    return tuple(cell(*segment[i:i + 3]) for i in range(len(segment) - 2))


def evolve_line_segment(segment, generations):
    for _ in range(generations):
        segment = update_line_segment(segment)
    return segment


def extinction_control(depth):
    # Outputs i in [-depth, depth] use inputs in [-2*depth, 2*depth].
    masks = set()
    for segment in product((0, 1), repeat=4 * depth + 1):
        pivot = 2 * depth
        flipped = segment[:pivot] + (1 - segment[pivot],) + segment[pivot + 1:]
        if evolve_line_segment(segment, depth) == evolve_line_segment(flipped, depth):
            masks.add("".join(map(str, segment)))
    return sorted(masks)


def cyclic_image(width):
    return {
        tuple(cell(row[i - 1], row[i], row[(i + 1) % width]) for i in range(width))
        for row in product((0, 1), repeat=width)
    }


def cyclic_avoids(row, pattern):
    return all(
        tuple(row[(i + j) % len(row)] for j in range(len(pattern))) != pattern
        for i in range(len(row))
    )


def check_end_around_fold():
    cases = 0
    for width in range(1, 11):
        R = 8 ** width
        for row in product((0, 1), repeat=width):
            X = sum(D * 8 ** i for i, D in enumerate(row))
            hi, lo = divmod(X * (3 + 8 + 3 * 8 ** (width - 1)), R)
            D = sum((row[i - 1] + 3 * row[i] + 3 * row[(i + 1) % width]) * 8 ** i
                    for i in range(width))
            assert lo + hi == D
            if all(row):
                assert D == R - 1 and D % (R - 1) == 0
            cases += 1
    return cases


def main():
    assert not extinction_control(1)
    assert not extinction_control(2)
    observed = extinction_control(3)
    expected = {"".join(free) for free in product("01", "1", "0", "1", "1", "1", "01", "1", "0", "0", "0", "01", "01")}
    assert set(observed) == expected
    assert "0101100100000" not in observed
    image = cyclic_image(8)
    avoids = {row for row in product((0, 1), repeat=8) if cyclic_avoids(row, (0, 1, 0, 1, 0))}
    assert image < avoids
    assert (len(image), len(avoids)) == (154, 206)

    specific_two_step_anf_top = sum(
        evolve_line_segment(segment, 2)[0]
        for segment in product((0, 1), repeat=5)
    ) % 2
    assert specific_two_step_anf_top == 1
    image5 = {update_line_segment(segment) for segment in product((0, 1), repeat=7)}
    assert len(image5) == 31 and (0, 1, 0, 1, 0) not in image5
    parities = []
    for coordinate, value in ((4, 1), (0, 1), (1, 0)):
        cube = [segment for segment in product((0, 1), repeat=5) if segment[coordinate] == value]
        assert len(cube) == 16 and set(cube) <= image5
        parities.append(sum(evolve_line_segment(segment, 2)[0] for segment in cube) % 2)
    assert parities == [1, 1, 0]
    print(json.dumps({
        "scope": "Finite computational controls using independently encoded local Rule 110, no Lean execution",
        "command": "python3 evidence/theorem-sources/rule110/finite_controls.py",
        "compiled_lean_gate": "NOT_RUN",
        "extinction": {
            "carrier_input_sites": {str(t): list(range(-2*t, 2*t + 1)) for t in (1, 2, 3)},
            "compared_output_sites": {str(t): list(range(-t, t + 1)) for t in (1, 2, 3)},
            "compared_context_counts": {"1": 32, "2": 512, "3": 8192},
            "extinction_context_counts": {"1": 0, "2": 0, "3": len(observed)},
            "exact_three_step_contexts": observed,
            "wildcard_pattern": "?10111?1000??",
            "adverse_control_context": "0101100100000"
        },
        "width_8_cyclic_image": {
            "input_rows": 256,
            "distinct_output_rows": len(image),
            "rows_avoiding_01010": len(avoids),
            "counterexamples_to_converse": len(avoids - image),
        },
        "affine_obstruction": {
            "two_step_anf_top_degree_5_coefficient": specific_two_step_anf_top,
            "one_step_image_5_window_count": len(image5),
            "fourth_parity_of_cubes_e_1_a_1_b_0": parities,
        },
        "fold": {
            "widths": list(range(1, 11)),
            "rows_checked": check_end_around_fold(),
            "all_one_modulus_distinction_checked": True,
        }
    }, indent=2))


if __name__ == "__main__":
    main()
