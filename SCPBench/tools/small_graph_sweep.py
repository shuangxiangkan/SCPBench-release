#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from scpbench.small_graph import (  # noqa: E402
    expand_parameter_specs,
    parse_parameter_spec,
    run_small_graph_sweep,
)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Run exact structure-connectivity checks over small topology/structure instances."
    )
    parser.add_argument("--topology", required=True)
    parser.add_argument("--structure", required=True)
    parser.add_argument(
        "--topology-param",
        action="append",
        default=[],
        type=_parse_parameter,
        help="Topology parameter KEY=VALUE. Integer ranges use KEY=a..b; tuples use KEY=a,b.",
    )
    parser.add_argument(
        "--structure-param",
        action="append",
        default=[],
        type=_parse_parameter,
        help="Structure parameter KEY=VALUE. Integer ranges use KEY=a..b.",
    )
    parser.add_argument("--max-cut-size", type=int)
    parser.add_argument("--max-combinations", type=int)
    parser.add_argument("--max-witnesses", type=int, default=1)
    parser.add_argument("--require-disjoint", action="store_true")
    parser.add_argument("--max-vertices", type=int)
    parser.add_argument("--include-witness", action="store_true")
    parser.add_argument("--output", type=Path, help="Optional path to write the JSON result.")
    args = parser.parse_args(argv)

    rows = run_small_graph_sweep(
        args.topology,
        args.structure,
        expand_parameter_specs(args.topology_param),
        expand_parameter_specs(args.structure_param),
        max_cut_size=args.max_cut_size,
        max_vertices=args.max_vertices,
        include_witness=args.include_witness,
        require_disjoint=args.require_disjoint,
        max_combinations=args.max_combinations,
        max_witnesses=args.max_witnesses,
    )
    text = json.dumps(rows, indent=2, ensure_ascii=False)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)
    return 0 if all(row.get("status") not in {"error"} for row in rows) else 1


def _parse_parameter(value: str):
    try:
        return parse_parameter_spec(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(str(exc)) from exc


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
