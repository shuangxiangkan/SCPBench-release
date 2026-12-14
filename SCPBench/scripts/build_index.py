#!/usr/bin/env python3
"""Build data/theorems.json, the index of all theorem records.

The theorem files under theorems/ are the source of truth. Run this script
after editing them:

    python3 SCPBench/scripts/build_index.py
"""
from __future__ import annotations

import json
from pathlib import Path

BENCH_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = BENCH_ROOT.parent
INDEX_PATH = BENCH_ROOT / "data" / "theorems.json"
THEOREM_SUFFIXES = (".structure.json", ".substructure.json")


def load_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def json_text(value) -> str:
    return json.dumps(value, indent=1, ensure_ascii=False) + "\n"


def theorem_files() -> list[Path]:
    return sorted(
        path
        for path in (BENCH_ROOT / "theorems").glob("*/*.json")
        if path.name.endswith(THEOREM_SUFFIXES)
    )


def validation_files() -> list[Path]:
    return sorted((BENCH_ROOT / "theorems").glob("*/*validation.json"))


def source_papers(source: dict) -> list[str]:
    papers: list[str] = []
    paper = source.get("paper")
    if isinstance(paper, str):
        papers.append(paper)
    for item in source.get("papers", []):
        if isinstance(item, str) and item not in papers:
            papers.append(item)
    return papers


def build_index() -> list[dict]:
    entries = []
    for path in theorem_files():
        theorem = load_json(path)
        validation_path = theorem.get("finite_validation")
        validation = load_json(REPO_ROOT / validation_path) if validation_path else None
        instances = validation.get("instances", []) if validation else []
        if validation:
            validation_status = "passed"
        elif theorem.get("boundary_case"):
            validation_status = "boundary_case"
        else:
            validation_status = "not_available"

        statement = theorem.get("statement", {})
        source = theorem.get("source", {})
        entries.append(
            {
                "theorem_group": theorem["theorem_group"],
                "topology": theorem["graph_family"],
                "structure": theorem["fault_structure"],
                "canonical_structure": theorem.get(
                    "canonical_structure", theorem["fault_structure"]
                ),
                "connectivity_type": theorem["connectivity_type"],
                "theorem_file": path.relative_to(REPO_ROOT).as_posix(),
                "statement": statement.get("plain"),
                "source_formula": statement.get("value"),
                "conditions": statement.get("conditions", []),
                "status": theorem["status"],
                "source_theorem": source.get("theorem"),
                "source_papers": source_papers(source),
                "finite_validation": validation_path,
                "finite_validation_status": validation_status,
                "instance_count": len(instances),
                "checked_instances": [
                    {
                        "topology_parameters": instance.get("topology_parameters", {}),
                        "structure_parameters": instance.get("structure_parameters", {}),
                        "exact_value": instance.get("exact_value"),
                    }
                    for instance in instances
                ],
            }
        )
    return entries


def main() -> int:
    index = build_index()
    content = json_text(index)
    INDEX_PATH.parent.mkdir(parents=True, exist_ok=True)
    if INDEX_PATH.exists() and INDEX_PATH.read_text(encoding="utf-8") == content:
        print(f"data/theorems.json is current ({len(index)} theorem records).")
    else:
        INDEX_PATH.write_text(content, encoding="utf-8")
        print(f"Wrote data/theorems.json ({len(index)} theorem records).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
