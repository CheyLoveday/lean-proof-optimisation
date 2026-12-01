"""Materialise a hash-locked Lake input in a new directory without invoking Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path


def prepare(plan_path: Path, destination: Path) -> None:
    root = Path(__file__).resolve().parents[2]
    plan = json.loads(plan_path.read_text())
    files = {}
    for entry in plan["sources"]:
        source = (root / entry["path"]).resolve()
        name = entry["module"] + ".lean"
        if not source.is_relative_to(root) or Path(name).name != name or name in files:
            raise ValueError(f"Invalid module source: {entry['path']}")
        data = source.read_bytes()
        if sha256(data).hexdigest() != entry["sha256"]:
            raise ValueError(f"Source digest mismatch: {source.name}")
        files[name] = data

    roots = json.dumps([entry["module"] for entry in plan["sources"]])
    config = f'name = "{plan["id"]}"\n\n[[lean_lib]]\nname = "Selected"\nroots = {roots}\n'
    files["lakefile.toml"] = config.encode("utf-8")
    files["lean-toolchain"] = (plan["lean_toolchain"] + "\n").encode("utf-8")
    destination.mkdir()
    for name, data in files.items():
        (destination / name).write_bytes(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    prepare(args.plan, args.destination)
