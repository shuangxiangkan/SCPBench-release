#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from scpbench.exact import compute_exact_structure_connectivity


def parse_parameter(value: str) -> tuple[str, object]:
    if "=" not in value:
        raise argparse.ArgumentTypeError("parameters must be KEY=VALUE")
    key, raw = value.split("=", 1)
    if not key:
        raise argparse.ArgumentTypeError("parameter key cannot be empty")
    if raw.startswith(("[", "{")):
        try:
            return key, json.loads(raw)
        except json.JSONDecodeError as exc:
            raise argparse.ArgumentTypeError(f"invalid JSON parameter: {value}") from exc
    if "," in raw:
        try:
            return key, tuple(int(part) for part in raw.split(",") if part)
        except ValueError as exc:
            raise argparse.ArgumentTypeError(f"invalid tuple parameter: {value}") from exc
    try:
        return key, int(raw)
    except ValueError:
        return key, raw


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--topology", required=True)
    parser.add_argument("--n", type=int)
    parser.add_argument("--structure", required=True)
    parser.add_argument("--topology-param", action="append", default=[], type=parse_parameter)
    parser.add_argument("--structure-param", action="append", default=[], type=parse_parameter)
    parser.add_argument("--max-cut-size", type=int)
    parser.add_argument(
        "--max-combinations",
        type=int,
        help="Stop after this many candidate cut combinations.",
    )
    parser.add_argument(
        "--max-witnesses",
        type=int,
        default=1,
        help="Store at most this many optimal cut witnesses (default: 1).",
    )
    parser.add_argument(
        "--connectivity-type",
        choices=("structure", "substructure"),
        help="Explicit connectivity type; cannot be combined with the legacy variant flags.",
    )
    parser.add_argument(
        "--substructure",
        action="store_true",
        help="compute kappa_s: each copy may be any connected subgraph of H, not H itself",
    )
    parser.add_argument(
        "--require-disjoint",
        action="store_true",
        help="only consider vertex-disjoint copies (non-standard; the literature allows overlap)",
    )
    args = parser.parse_args(argv)

    topology_parameters = dict(args.topology_param)
    structure_parameters = dict(args.structure_param)

    result = compute_exact_structure_connectivity(
        args.topology,
        args.structure,
        args.max_cut_size,
        topology_parameters=topology_parameters,
        structure_parameters=structure_parameters,
        require_disjoint=args.require_disjoint,
        n=args.n,
        substructure=args.substructure,
        connectivity_type=args.connectivity_type,
        max_combinations=args.max_combinations,
        max_witnesses=args.max_witnesses,
    )
    print(json.dumps(result.to_json(), indent=2, ensure_ascii=False))
    return 0 if result.exact_value is not None else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
