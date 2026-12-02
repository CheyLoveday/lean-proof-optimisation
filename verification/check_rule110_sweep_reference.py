"""Compare the archived 1,056 Python models with the locked, cellwise Rule 110 specification."""

import argparse
import hashlib
import json
import subprocess
import sys
import types
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = "docs/data/interactive.json"
SPEC = "evidence/theorem-sources/rule110/Spec.lean"
SPEC_SHA = "b63901fc9a25db8ae45081a0a1a239523e44cd1650146284dd2ee2e3e0322da0"
MODEL = {
    "revision": "506772954fb8569f0a23b5337972d9cf0674a809",
    "path": "scripts/r110_matrix.py",
    "sha256": "3fe19875ca461c001aabf1e129a7226f95c6dd7b75f8df5a2afd2ab499f77abc",
}
SEEDS = [0, 1, 2**31, 2**32 - 1, 123456789]
DEPTHS = [0, 1, 2, 4, 8]
TRUTH = (0, 1, 1, 1, 0, 1, 1, 0)  # 000 through 111 in Spec.rule110.


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def archived_model(workbench):
    revision_path = MODEL["revision"] + ":" + MODEL["path"]
    source = subprocess.check_output(["git", "-C", str(workbench), "show", revision_path])
    require(sha(source) == MODEL["sha256"], "Unexpected archived model bytes")
    module = types.ModuleType("archived_rule110_sweep")
    sys.modules[module.__name__] = module  # The pinned module declares a dataclass.
    exec(compile(source, revision_path, "exec"), module.__dict__)
    return module


def seed_row(seed, mask_first=False):
    # caMix32 takes a Nat. The first multiplication is the first 32-bit truncation.
    row = [1, 0]
    for site in range(2, 256):
        x = seed + (site + 1) * 0x9E3779B9
        if mask_first:  # Deliberately wrong control.
            x %= 2**32
        x = ((x ^ (x // 2**16)) * 0x7FEB352D) % 2**32
        x = ((x ^ (x // 2**15)) * 0x846CA68B) % 2**32
        row.append(((x ^ (x // 2**16)) // 2**31) % 2)
    return row


def step(row, mirror=False):
    left, right = (-1, 1) if not mirror else (1, -1)
    return [TRUTH[4 * row[(i + left) % 256] + 2 * bit + row[(i + right) % 256]]
            for i, bit in enumerate(row)]


def encode(row):
    return sum(bit << i for i, bit in enumerate(row))


def run(workbench):
    data_bytes = (ROOT / DATA).read_bytes()
    data = json.loads(data_bytes)
    require(sha((ROOT / SPEC).read_bytes()) == SPEC_SHA, "Unexpected locked specification")
    matrix = data["matrix"]
    require(matrix["oracle_model_origin"] == MODEL, "Unexpected model provenance")
    require(matrix["ring_cells"] == 256 and matrix["seeds"] == SEEDS and matrix["depths"] == DEPTHS,
            "Unexpected input domain")
    model = archived_model(workbench)
    for left, centre, right in product(range(2), repeat=3):
        packed = (left << 255) + centre + (right << 1)
        require(model.evolve_reference(packed, 1) % 2 == TRUTH[4 * left + 2 * centre + right],
                "Local truth table disagrees at the cyclic boundary")

    cases = {}
    mask_failures = mirror_failures = 0
    for seed in SEEDS:
        row = seed_row(seed)
        initial = encode(row)
        require(initial == model.initial_reference(seed), f"Initial row disagrees for seed {seed}")
        mask_failures += row != seed_row(seed, mask_first=True)
        mirror_failures += step(row) != step(row, mirror=True)
        for depth in range(max(DEPTHS) + 1):
            if depth in DEPTHS:
                value = encode(row)
                cases[(depth << 32) | seed] = value
                require(value == model.evolve_reference(initial, depth),
                        f"Historical reference differs for seed {seed}, depth {depth}")
            row = step(row)
    require(mask_failures > 0 and mirror_failures > 0, "A mutated control went undetected")

    configs = model.matrix()
    ids = {cfg.id for cfg in configs}
    grid = {row[-2]: row[:-2] for row in data["grid"]}
    require(len(configs) == len(ids) == len(data["grid"]) == 1056 and ids == grid.keys(),
            "Incomplete or nonmatching configuration roster")
    checked = 0
    for cfg in configs:
        require([getattr(cfg, field) for field in data["fields"]] == grid[cfg.id],
                f"Factor values differ for {cfg.id}")
        for packed, expected in cases.items():
            require(model.simulate(cfg, packed) == expected, f"Model {cfg.id} differs on {packed}")
            checked += 1
    return {
        "status": "FINITE_CERTIFICATE",
        "scope": "Fresh Python review of seeded 256-cell rings. Each configuration was evaluated through its historical Python model. Constant spelling is a generated-source parameter with identical model arithmetic.",
        "locked_specification": {"path": SPEC, "sha256": SPEC_SHA},
        "archived_model": MODEL,
        "public_data": {"path": DATA, "sha256": sha(data_bytes)},
        "review_source": {"path": "verification/" + Path(__file__).name, "sha256": sha(Path(__file__).read_bytes())},
        "seeds": SEEDS, "update_counts": DEPTHS,
        "local_truth_table_triples_checked_at_the_ring_boundary": 8,
        "independently_reconstructed_initial_rows_matched": len(SEEDS),
        "archived_bit_parallel_reference_matches": len(cases),
        "distinct_configurations": len(configs),
        "model_outputs_matching_cellwise_dynamics": checked,
        "negative_controls": {
            "seeds_rejecting_premature_32_bit_truncation": mask_failures,
            "seeds_rejecting_reversal_of_left_and_right_at_step_one": mirror_failures,
        },
        "lean_execution_and_resource_measurement": "NOT_RUN",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbench", type=Path, help="Checkout containing the pinned Workbench commit")
    parser.add_argument("--output", type=Path, help="Optional receipt destination (default: stdout)")
    args = parser.parse_args()
    result = json.dumps(run(args.workbench), indent=2) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    else:
        sys.stdout.write(result)
