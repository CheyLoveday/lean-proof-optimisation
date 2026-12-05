"""Recalculate the interactive edition's resource vectors from public files."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
from statistics import median


ROOT = Path(__file__).resolve().parents[1]
FIELDS = ["width", "gather", "lane_bits", "packing", "constants", "assembly", "transition", "state"]
INPUTS = [12551916119, 18550129185, 34820276714]
ROUNDS = {"first": 32, "wide": 8}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def frontier(vectors):
    def improves(first, second):
        return all(a <= b for a, b in zip(first, second, strict=True)) and first != second

    return sorted(name for name, vector in vectors.items()
                  if not any(improves(other, vector) for other in vectors.values()))


def check_grid(data):
    gather_widths = {"butterfly": (8, 16, 32, 64, 128, 256), "multiply": (8, 16, 32), "scalar": (8, 16)}
    remaining = ((64, 128), ("direct", "recurrence"), ("structural", "literal"), ("shift_or", "horner"),
                 ("negative", "positive", "positive_masked"), ("dense", "sparse"))
    configurations = {(width, method, *tail)
                      for method, widths in gather_widths.items() for width in widths for tail in product(*remaining)}
    require(data["fields"] == FIELDS, "Unexpected grid fields")
    ids = set()
    hashes = set()
    actual = set()
    for row in data["grid"]:
        values, (identifier, source_hash) = row[:-2], row[-2:]
        expected = sha256(json.dumps(dict(zip(FIELDS, values, strict=True)), sort_keys=True).encode()).hexdigest()[:16]
        require(identifier == expected and re.fullmatch(r"[a-f0-9]{64}", source_hash),
                f"Invalid grid source identity: {identifier}")
        actual.add(tuple(values))
        ids.add(identifier)
        hashes.add(source_hash)
    require(actual == configurations and len(data["grid"]) == len(ids) == len(hashes) == len(configurations) == 1056,
            "Grid is incomplete or contains duplicate designs")
    finite = data["matrix"]
    require(finite["ring_cells"] == 256 and finite["seeds"] == [0, 1, 2147483648, 4294967295, 123456789]
            and finite["depths"] == [0, 1, 2, 4, 8] and finite["mismatches"] == []
            and finite["configurations"] == len(ids)
            and finite["cases_checked"] == len(ids) * len(finite["seeds"]) * len(finite["depths"]),
            "Finite-control coverage differs from the published selection")
    return ids


def check_replays(data, ids):
    timings, replay = data["timings"], data["replay"]
    require(set(timings) <= ids and replay["inputs"] == INPUTS and replay["lean"] == "4.33.1",
            "Unknown timed design or unexpected replay selection")
    require(Counter(row["round"] for row in timings.values()) == ROUNDS,
            "The replay rounds must contain exactly 32 and 8 timed designs")
    costs = {}
    for identifier, run in timings.items():
        cases = run["cases"]
        require([case["input"] for case in cases] == INPUTS, f"Mismatched timed inputs: {identifier}")
        for case in cases:
            for key in ("wall_ns", "peak_rss_kib"):
                values = case[key]
                require(len(values) == 3 and all(type(value) is int and value > 0 for value in values),
                        f"Incomplete or invalid {key} samples: {identifier}")
        costs[identifier] = [sum(median(case["wall_ns"]) for case in cases),
                             max(max(case["peak_rss_kib"]) for case in cases)]
    for lane, expected in ROUNDS.items():
        round_data = replay["rounds"][lane]
        require(round_data["count"] == expected and round_data["wrong_output_control"]["status"] == "rejected",
                f"Missing recorded adverse check: {lane}")
    return costs


def check_public_cohorts(data):
    paths = {
        "mertens": "evidence/measurements/recovered/mertens-fourway.json",
        "permanent": "evidence/measurements/recovered/permanent-threeway.json",
        "sha": "evidence/measurements/sha256-replay.json",
    }
    inputs = {}
    for name, path in paths.items():
        raw = (ROOT / path).read_bytes()
        origin = data["public_origins"][name]
        require(origin["path"] == path and sha256(raw).hexdigest() == origin["sha256"],
                f"Unbound public measurement origin: {name}")
        inputs[name] = json.loads(raw)

    vectors = {name: {} for name in paths}
    mertens = inputs["mertens"]
    mertens_cases = {arm: [row for row in mertens["records"] if row["candidate"] == arm]
                     for arm in mertens["aggregates"]}
    require(len({frozenset(row["input"] for row in cases) for cases in mertens_cases.values()}) == 1,
            "Mertens arms use different inputs")
    for arm, cases in mertens_cases.items():
        require(len(cases) == len({row["input"] for row in cases}) == 6
                and all(len(row["local_callgrind_ir_samples"]) == 1 for row in cases),
                f"Missing Mertens cases or unmatched instruction samples: {arm}")
        vectors["mertens"][arm] = [
            sum(row["local_callgrind_ir_samples"][0] for row in cases),
            max(max(row["peak_rss_kb_samples"]) for row in cases),
            max(row["target_export"]["bytes"] for row in cases),
        ]
    permanent = inputs["permanent"]["arms"]
    require(len({frozenset((row["case_id"], row["input"]) for row in entry["records"])
                 for entry in permanent.values()}) == 1,
            "Permanent arms use different inputs")
    for arm, entry in permanent.items():
        cases = entry["records"]
        require(len(cases) == len({row["case_id"] for row in cases}) == 15, f"Missing Permanent cases: {arm}")
        vectors["permanent"][arm] = [sum(row["median_wall_ns"] for row in cases),
                                     max(row["peak_rss_kb"] for row in cases), entry["comparator_full_export_bytes"]]
    sha = inputs["sha"]
    for arm in ("baseline", "candidate"):
        samples = [row["Ir"] for row in sha["records"] if row["label"] == arm]
        require(len(samples) == 2, f"Missing SHA-256 counter samples: {arm}")
        vectors["sha"][arm] = [median(samples), sha["raw_closure"][arm]["bytes"]]

    for name, expected in vectors.items():
        rows = data["publicRows"][name]
        require(len(rows) == len(expected) and {row["id"]: row["values"] for row in rows} == expected,
                f"Displayed vectors differ from retained observations: {name}")
        if name in ("mertens", "permanent"):
            require(frontier(expected) == sorted(inputs[name]["pareto"]["observed_nondominated"]),
                    f"Recorded frontier differs from the measurement vectors: {name}")
    return {name: frontier(values) for name, values in vectors.items()}


def verify(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    require(data["schema"] == "lean-proof-optimisation-interactive-v1", "Unsupported interactive data")
    ids = check_grid(data)
    costs = check_replays(data, ids)
    frontiers = check_public_cohorts(data)
    for name in ROUNDS:
        frontiers[name] = frontier({key: values for key, values in costs.items() if data["timings"][key]["round"] == name})

    receipt = json.loads((ROOT / "evidence/verification/rule110/sweep-reference-review.json").read_bytes())
    require(receipt["public_data"]["sha256"] == sha256(raw).hexdigest()
            and receipt["distinct_configurations"] == len(ids)
            and receipt["model_outputs_matching_cellwise_dynamics"] == data["matrix"]["cases_checked"],
            "The published extract differs from its independent finite-control receipt")
    return {"configurations": len(ids), "recorded_finite_checks": data["matrix"]["cases_checked"],
            "timed_designs": len(costs), "replays": 9 * len(costs), "frontiers": frontiers}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, nargs="?", default=ROOT / "docs/data/interactive.json")
    args = parser.parse_args()
    try:
        outcome = verify(args.data)
    except (OSError, ValueError, TypeError, KeyError, IndexError) as error:
        parser.exit(1, f"Interactive evidence rejected: {error}\n")
    print(json.dumps(outcome, sort_keys=True, indent=2))
