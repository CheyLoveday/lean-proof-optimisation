"""Export public configuration and measurement data from pinned Workbench records."""

import argparse
import hashlib
import json
import statistics
import subprocess
from pathlib import Path


MATRIX_REV = "506772954fb8569f0a23b5337972d9cf0674a809"
TIMING_REV = "beba79c44ae3b944c205763d674abfc52ea46feb"
HALO_REV = "93394e256ef9c75c8c7369bf83b13b8ebeebcbc6"
PUBLIC_REV = "0a8f30ba3db67eb38b88eccb1f3433694f17767f"
MATRIX_DIR = "problems/ca-rule110/experiments/sweep1056/"
ROUNDS = {
    "first": "runs/20261116T055007339378Z-rule110-priority-tranche-01/",
    "wide": "runs/20261116T055559234994Z-rule110-priority-widening-02/",
}
FIELDS = ["width", "gather", "lane_bits", "packing", "constants", "assembly", "transition", "state"]
INPUTS = [12551916119, 18550129185, 34820276714]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(repo, rev, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", rev + ":" + path])


def receipt(repo, rev, path):
    raw = blob(repo, rev, path)
    return json.loads(raw), {"revision": rev, "path": path, "sha256": digest(raw)}


def sweep(corpus):
    matrix_bytes = blob(corpus, MATRIX_REV, MATRIX_DIR + "matrix-1056.jsonl")
    matrix_manifest, manifest_origin = receipt(corpus, MATRIX_REV, MATRIX_DIR + "matrix-manifest.json")
    oracle, oracle_origin = receipt(corpus, MATRIX_REV, MATRIX_DIR + "oracle-report.json")
    oracle_spec, oracle_spec_origin = receipt_from_text(corpus, MATRIX_REV, "scripts/sweep_rule110.py")
    _, model_origin = receipt_from_text(corpus, MATRIX_REV, "scripts/r110_matrix.py")
    assert digest(matrix_bytes) == matrix_manifest["matrix_file_sha256"]
    assert (oracle["configurations"], oracle["cases_checked"], oracle["status"], oracle["mismatches"]) == (1056, 26400, "pass", [])
    assert "BOUNDARY_SEEDS = (0, 1, 2**31, 2**32-1, 123456789)" in oracle_spec
    assert "for t in (0,1,2,4,8)" in oracle_spec
    grid = {}
    for line in matrix_bytes.splitlines():
        row = json.loads(line)
        key = digest(json.dumps(row["configuration"], sort_keys=True).encode())[:16]
        assert row["id"] == key and key not in grid
        grid[key] = row
    assert len(grid) == len({row["source_sha256"] for row in grid.values()}) == 1056
    samples = {}
    rounds = {}
    for label, directory in ROUNDS.items():
        summary, origin = receipt(corpus, TIMING_REV, directory + "summary-000.json")
        host, host_origin = receipt(corpus, TIMING_REV, directory + "host.json")
        control, control_origin = receipt(corpus, TIMING_REV, directory + "records/incorrect-control.json")
        assert control["status"] == "rejected" and control["failure"]["kind"] == "oracle-mismatch"
        count = 32 if label == "first" else 8
        assert summary["passed"] == summary["attempted"] == len(summary["ranked"]) == count
        rounds[label] = {
            "summary_origin": origin,
            "runner_origin": host_origin,
            "machine": host["host"]["machine"],
            "timer_sha256": host["timer_sha256"],
            "exporter_sha256": host["exporter_sha256"],
            "lock_sha256": host["lock_sha256"],
            "count": count,
            "wrong_output_control": {"status": control["status"], "reason": control["failure"]["kind"], "origin": control_origin},
        }
        for ranked in summary["ranked"]:
            key = ranked["id"]
            record, raw_origin = receipt(corpus, TIMING_REV, directory + "records/" + key + ".json")
            assert key not in samples and record["status"] == "pass"
            assert record["proof_status"] == "NOT_PROVED_EXPERIMENTAL"
            assert all(grid[key][field] == record[field] == ranked[field] for field in ("id", "source_sha256", "configuration"))
            cases = []
            medians = []
            for case in record["cases"]:
                replays = case["samples"]
                assert len(replays) == 3 and all(r["phase"] == "complete" and r["instructions"] is None for r in replays)
                ns = [r["wall_ns"] for r in replays]
                rss = [r["peak_rss_kb"] for r in replays]
                assert statistics.median(ns) == case["median"]
                assert max(rss) == case["peak_rss_kb"]
                medians.append(case["median"])
                cases.append({
                    "input": case["n"],
                    "wall_ns": ns,
                    "peak_rss_kib": rss,
                    "expected_value_sha256": case["expected_sha256"],
                    "target_export_sha256": case["export_sha256"],
                })
            assert [case["input"] for case in cases] == INPUTS
            assert sum(medians) == ranked["total"]
            assert max(max(case["peak_rss_kib"]) for case in cases) == ranked["max_peak_rss_kb"]
            samples[key] = {"round": label, "record_sha256": raw_origin["sha256"], "cases": cases}
    return {
        "fields": FIELDS,
        "matrix": {
            "status": "FINITE_CERTIFICATE",
            "origin": {"revision": MATRIX_REV, "path": MATRIX_DIR + "matrix-1056.jsonl", "sha256": digest(matrix_bytes)},
            "manifest_origin": manifest_origin,
            "oracle_origin": oracle_origin,
            "oracle_code_origin": oracle_spec_origin,
            "oracle_model_origin": model_origin,
            "ring_cells": 256,
            "seeds": [0, 1, 2147483648, 4294967295, 123456789],
            "depths": [0, 1, 2, 4, 8],
            "configurations": oracle["configurations"],
            "cases_checked": oracle["cases_checked"],
            "mismatches": oracle["mismatches"],
        },
        "replay": {"status": "MEASURED", "lean": "4.33.1", "inputs": INPUTS, "rounds": rounds},
        "grid": [[*(row["configuration"][field] for field in FIELDS), key, row["source_sha256"]] for key, row in grid.items()],
        "timings": samples,
    }


def receipt_from_text(repo, rev, path):
    raw = blob(repo, rev, path)
    return raw.decode(), {"revision": rev, "path": path, "sha256": digest(raw)}


def discoveries(corpus):
    operators, operator_origin = receipt(corpus, TIMING_REV, "runs/20261116T072658813225Z-rule110-priority-primitive-03/operator-pairs.json")
    combined, combined_origin = receipt(corpus, TIMING_REV, "results/r110-factorial-complete/complete-analysis.json")
    halo, halo_origin = receipt(corpus, HALO_REV, "results/r110-052-search/linux-halo2/modal.json")
    operator_pairs = []
    for pair in operators["results"].values():
        assert pair["cycles_per_input"] == 4
        cases = [{key: case[key] for key in ("n", "notation_median", "primitive_median")} for case in pair["cases"]]
        assert [case["n"] for case in cases] == INPUTS
        assert all(case["notation_median"] > case["primitive_median"] for case in cases)
        operator_pairs.append({"design": pair["notation_id"], "packing": pair["configuration"]["packing"], "cases": cases})
    fourway = combined["fourway"]
    assert fourway["null_cases_passing"] == 0 and not fourway["positive_interaction_survives_null"]
    fold = next(pair for pair in combined["pairs"] if pair["label"] == "fold-only")
    assert halo["status"] == "complete"
    halo_rows = []
    for run in (0, 1):
        arms = {arm: {row["n"]: row["callgrind_ir"] for row in halo["records"] if row["round"] == run and row["arm"] == arm and row["callgrind_ir"] is not None} for arm in ("052", "halo2")}
        assert len(arms["052"]) == 6 and arms["052"].keys() == arms["halo2"].keys()
        halo_rows.append({
            "repeat": run + 1,
            "cases": [{"input": n, "reference_ir": count, "halo_ir": arms["halo2"][n]} for n, count in sorted(arms["052"].items())],
        })
    assert [sum(row["reference_ir"] - row["halo_ir"] for row in repeat["cases"]) for repeat in halo_rows] == [5190, 6975]
    return {
        "operators": {"origin": operator_origin, "cycles_per_input": 4, "pairs": operator_pairs},
        "factorial": {
            "origin": combined_origin,
            "cells": fourway["sources"],
            "cycles_per_case": fourway["cycles_per_case"],
            "null_cycles_per_case": fourway["null_cycles_per_case"],
            "totals_ns": fourway["sum_cell_case_median_wall_ns"],
            "interaction_checks": [
                {"input": case["n"], "real": case["real"], "null": case["null"], "passed": case["survives_null_screen"]}
                for case in fourway["per_case"]
            ],
            "fold_pair_totals": fold["totals"],
        },
        "halo": {"origin": halo_origin, "scope": "First two six-input Linux repeats with copy controls", "repeats": halo_rows},
    }


def public_comparisons(publication):
    specs = {
        "mertens": (
            "evidence/measurements/recovered/mertens-fourway.json",
            [
                ("mertens-000-official", "Factor-list reference"),
                ("mertens-l2-odd-half-filter-cancellation", "Filter the odd tail"),
                ("mertens-l2-odd-half-succ-induction", "Build the odd tail by induction"),
                ("mertens-l3-per-value-2adic", "Full-range 2-adic shortcut"),
            ],
            "aggregates",
        ),
        "permanent": (
            "evidence/measurements/recovered/permanent-threeway.json",
            [("l0", "Reference"), ("l2", "Restrict support at size 16"), ("l3", "Restrict support at every size")],
            "arms",
        ),
        "sha": (
            "evidence/measurements/sha256-replay.json",
            [("baseline", "Build a list of pairs"), ("candidate", "Traverse the lists directly")],
            None,
        ),
    }
    comparisons = {}
    origins = {}
    for name, (path, labels, key) in specs.items():
        data, origins[name] = receipt(publication, PUBLIC_REV, path)
        rows = []
        for row_id, label in labels:
            if key:
                values = [data[key][row_id][m] for m in data["pareto"]["objectives_minimise"]]
            else:
                values = [data["ir_medians"][row_id], data["raw_closure"][row_id]["bytes"]]
            rows.append({"id": row_id, "label": label, "values": values})
        comparisons[name] = rows
    return comparisons, origins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbench", type=Path, help="Authorised checkout with the two sweep revisions and the Halo2 revision")
    parser.add_argument("output", type=Path, help="Path of the derived JSON export")
    args = parser.parse_args()
    records = {"schema": "lean-proof-optimisation-interactive-v1", **sweep(args.workbench)}
    records["discoveries"] = discoveries(args.workbench)
    records["publicRows"], records["public_origins"] = public_comparisons(Path(__file__).resolve().parents[1])
    # Keep the large grid easy to inspect in GitHub's file reader.
    grid_lines = ",\n    ".join(json.dumps(row) for row in records.pop("grid"))
    header = json.dumps(records, indent=2, ensure_ascii=False)
    content = header[:-2] + ',\n  "grid": [\n    ' + grid_lines + "\n  ]\n}\n"
    assert len(json.loads(content)["timings"]) == 40
    args.output.write_text(content, encoding="utf-8")


if __name__ == "__main__":
    main()
