#!/usr/bin/env python3
"""Recompute stored exact values with the exact solver and compare.

    # one record
    python3 SCPBench/scripts/recheck_instances.py --group hypercube-k12-structure

    # every stored instance whose original search examined at most 200,000 sets
    python3 SCPBench/scripts/recheck_instances.py --max-stored-combinations 200000

An instance is skipped when the number of sets examined in the stored run
exceeds --max-stored-combinations; this keeps the default run short. Pass a
larger bound to recompute the expensive instances as well.
"""
from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from scpbench.exact import compute_exact_structure_connectivity  # noqa: E402

from build_index import REPO_ROOT, load_json, validation_files  # noqa: E402


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--group",
        action="append",
        default=[],
        help="Only recompute this theorem_group (repeatable).",
    )
    parser.add_argument(
        "--connectivity-type",
        choices=("structure", "substructure"),
        help="Only recompute one connectivity type.",
    )
    parser.add_argument(
        "--max-stored-combinations",
        type=int,
        default=200_000,
        help="Skip instances whose stored run examined more sets (default: 200000).",
    )
    args = parser.parse_args(argv)

    wanted = set(args.group)
    found: set[str] = set()
    checked = skipped = 0
    mismatches: list[str] = []
    started = time.monotonic()

    for path in validation_files():
        document = load_json(path)
        group = document.get("theorem_group")
        if wanted and group not in wanted:
            continue
        if args.connectivity_type and document.get("connectivity_type") != args.connectivity_type:
            continue
        found.add(group)
        for instance in document.get("instances", []):
            stored_work = instance.get("checked_combinations")
            if isinstance(stored_work, int) and stored_work > args.max_stored_combinations:
                skipped += 1
                continue
            result = compute_exact_structure_connectivity(
                instance["topology"],
                instance["structure"],
                topology_parameters=instance.get("topology_parameters", {}),
                structure_parameters=instance.get("structure_parameters", {}),
                connectivity_type=document["connectivity_type"],
            )
            checked += 1
            if result.exact_value != instance.get("exact_value"):
                mismatches.append(
                    f"{path.relative_to(REPO_ROOT)}: {instance.get('topology_parameters')} "
                    f"{instance.get('structure_parameters')}: stored "
                    f"{instance.get('exact_value')}, recomputed {result.exact_value}"
                )

    missing = wanted - found
    if missing:
        print(f"ERROR: no stored instances for {sorted(missing)}", file=sys.stderr)
        return 2
    for line in mismatches:
        print(f"MISMATCH: {line}", file=sys.stderr)
    elapsed = time.monotonic() - started
    print(
        f"Recomputed {checked} instances in {elapsed:.1f} s "
        f"({skipped} skipped as too expensive): {len(mismatches)} mismatches."
    )
    return 1 if mismatches else 0


if __name__ == "__main__":
    raise SystemExit(main())
