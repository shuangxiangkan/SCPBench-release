#!/usr/bin/env python3
"""Consistency check of the benchmark data.

    python3 SCPBench/scripts/check_benchmark.py

The check reads the files only; it does not rerun the exact solver. Use
recheck_instances.py to recompute stored exact values.
"""
from __future__ import annotations

import json
import sys
from collections import Counter

from build_index import (
    BENCH_ROOT,
    INDEX_PATH,
    REPO_ROOT,
    build_index,
    load_json,
    theorem_files,
    validation_files,
)

CONNECTIVITY_TYPES = {"structure", "substructure"}
STATUSES = {"published", "catalog_stub"}


def main() -> int:
    errors: list[str] = []

    for path in BENCH_ROOT.rglob("*.json"):
        try:
            load_json(path)
        except (OSError, json.JSONDecodeError) as exc:
            errors.append(f"invalid JSON {path.relative_to(REPO_ROOT)}: {exc}")
    if errors:
        return finish(errors)

    index = build_index()
    if not INDEX_PATH.exists() or load_json(INDEX_PATH) != index:
        errors.append("data/theorems.json is stale; run scripts/build_index.py")

    groups = Counter(entry["theorem_group"] for entry in index)
    duplicates = sorted(group for group, count in groups.items() if count > 1)
    if duplicates:
        errors.append(f"duplicate theorem groups: {duplicates}")

    referenced_sidecars: Counter[str] = Counter()
    instance_count = 0
    for path in theorem_files():
        theorem = load_json(path)
        group = theorem.get("theorem_group", path.name)
        if theorem.get("connectivity_type") not in CONNECTIVITY_TYPES:
            errors.append(f"{group}: unknown connectivity_type")
        if theorem.get("status") not in STATUSES:
            errors.append(f"{group}: unknown status {theorem.get('status')!r}")
        if theorem.get("status") == "published" and theorem["statement"].get("value") is None:
            errors.append(f"{group}: published record without a formula")
        for field in ("topology_definition", "structure_definition"):
            target = theorem.get(field)
            if target and not (REPO_ROOT / target).exists():
                errors.append(f"{group}: missing {field} {target}")
        structure_definition = theorem.get("structure_definition")
        if structure_definition and (REPO_ROOT / structure_definition).exists():
            definition_id = load_json(REPO_ROOT / structure_definition).get("id")
            if theorem.get("canonical_structure") != definition_id:
                errors.append(
                    f"{group}: canonical_structure {theorem.get('canonical_structure')!r} "
                    f"disagrees with definition id {definition_id!r}"
                )
        sidecar = theorem.get("finite_validation")
        if not sidecar:
            continue
        referenced_sidecars[sidecar] += 1
        if not (REPO_ROOT / sidecar).exists():
            errors.append(f"{group}: missing finite validation {sidecar}")
            continue
        document = load_json(REPO_ROOT / sidecar)
        if document.get("theorem_group") != group:
            errors.append(f"{group}: sidecar {sidecar} belongs to another record")
        if document.get("connectivity_type") != theorem.get("connectivity_type"):
            errors.append(f"{group}: sidecar connectivity_type differs from the record")
        if not document.get("instances"):
            errors.append(f"{group}: sidecar without instances")
        for number, instance in enumerate(document.get("instances", [])):
            instance_count += 1
            if instance.get("status") != "exact":
                errors.append(f"{group}: instance {number} is not exact")
            if instance.get("exact_value") != instance.get("expected_formula_value"):
                errors.append(
                    f"{group}: instance {number} has exact value "
                    f"{instance.get('exact_value')} but the formula gives "
                    f"{instance.get('expected_formula_value')}"
                )

    for path in validation_files():
        relative = path.relative_to(REPO_ROOT).as_posix()
        if referenced_sidecars[relative] != 1:
            errors.append(
                f"{relative}: referenced by {referenced_sidecars[relative]} records, expected 1"
            )

    if errors:
        return finish(errors)

    papers = {paper for entry in index for paper in entry["source_papers"]}
    by_type = Counter(entry["connectivity_type"] for entry in index)
    by_status = Counter(entry["status"] for entry in index)
    with_instances = sum(1 for entry in index if entry["instance_count"])
    print("SCPBench consistency check passed.")
    print(f"  theorem records:            {len(index)}")
    print(f"    structure / substructure: {by_type['structure']} / {by_type['substructure']}")
    print(f"    published / catalog_stub: {by_status['published']} / {by_status['catalog_stub']}")
    print(f"  source papers:              {len(papers)}")
    print(f"  network families:           {len({entry['topology'] for entry in index})}")
    print(f"  records with exact values:  {with_instances}")
    print(f"  exact finite instances:     {instance_count}")
    return 0


def finish(errors: list[str]) -> int:
    for error in errors:
        print(f"ERROR: {error}", file=sys.stderr)
    print(f"SCPBench consistency check failed with {len(errors)} error(s).", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
