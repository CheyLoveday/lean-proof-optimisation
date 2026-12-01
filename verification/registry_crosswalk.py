"""Generate the Lean declaration crosswalk from the theorem registry."""

from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path


def main() -> None:
    path = Path(__file__).resolve().parent
    registry = path.parent / "evidence" / "theorem-registry.jsonl"
    data = registry.read_bytes()
    rows = [json.loads(line) for line in data.splitlines()]
    families = defaultdict(list)
    archived = 0
    for row in rows:
        if row["publication_status"] == "INVENTORIED":
            archived += 1
        else:
            families[row["family"]].append(row)
    lines = [
        "# Mathematical claim to Lean crosswalk",
        "",
        "Generated reading copy. Edit the [theorem registry](../evidence/theorem-registry.jsonl).",
        "",
        f"Registry SHA-256 `{sha256(data).hexdigest()}`.",
        "Generate with `python3 verification/registry_crosswalk.py` from the repository root.",
        "",
        "The [theorem overview](../THEOREMS.md) explains domains and bridges. Each",
        "row below retains its proof or certificate scope. The machine registry gives",
        "the exact statement, hypotheses, source identity, dependency and axiom status.",
        f"The {archived:,} discovery-only snapshots remain in the machine registry.",
        "",
    ]
    titles = {"rule110": "Rule 110", "primecount": "Prime counting", "sha256": "SHA-256",
              "polydisc": "Polynomial discriminant", "arithmetic": "Arithmetic compression"}
    for family, records in families.items():
        lines.extend([f"## {titles.get(family, family.capitalize())}", "",
                      "| Claim ID | Lean declaration | Evidence scope | Source or ordinary proof |",
                      "| --- | --- | --- | --- |"])
        for row in records:
            name = row["lean_declaration"]
            if isinstance(name, list):
                name = ", ".join(name)
            declaration = f"`{name}`" if name else "Ordinary argument or finite certificate"
            public = row.get("evidence_path")
            line = row.get("source_line")
            suffix = f"#L{line}" if line and public and public.endswith(".lean") else ""
            source = f"[Inspect](../{public}{suffix})" if public else "See registry"
            lines.append(f"| `{row['theorem_id']}` | {declaration} | {row['proof_status']} | {source} |")
        lines.append("")
    (path / "CLAIM-CROSSWALK.md").write_text("\n".join(lines))


if __name__ == "__main__":
    main()
