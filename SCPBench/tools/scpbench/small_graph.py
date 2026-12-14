from __future__ import annotations

import itertools
from dataclasses import dataclass

from .exact import compute_exact_structure_connectivity
from .registry import get_topology


ParameterValue = int | str | tuple[int, ...]


@dataclass(frozen=True)
class ParameterSpec:
    key: str
    values: tuple[ParameterValue, ...]


def parse_parameter_spec(value: str) -> ParameterSpec:
    if "=" not in value:
        raise ValueError("parameters must be KEY=VALUE")
    key, raw = value.split("=", 1)
    if not key:
        raise ValueError("parameter key cannot be empty")
    return ParameterSpec(key, _parse_values(raw))


def expand_parameter_specs(specs: list[ParameterSpec]) -> list[dict[str, ParameterValue]]:
    if not specs:
        return [{}]
    expanded = []
    for values in itertools.product(*(spec.values for spec in specs)):
        expanded.append({spec.key: value for spec, value in zip(specs, values)})
    return expanded


def run_small_graph_sweep(
    topology_id: str,
    structure_id: str,
    topology_parameters: list[dict[str, ParameterValue]],
    structure_parameters: list[dict[str, ParameterValue]],
    max_cut_size: int | None = None,
    max_vertices: int | None = None,
    include_witness: bool = False,
    require_disjoint: bool = False,
    max_combinations: int | None = None,
    max_witnesses: int = 1,
) -> list[dict]:
    rows: list[dict] = []
    topology_cases = topology_parameters or [{}]
    structure_cases = structure_parameters or [{}]

    for topology_case, structure_case in itertools.product(topology_cases, structure_cases):
        row = {
            "topology": topology_id,
            "topology_parameters": dict(topology_case),
            "structure": structure_id,
            "structure_parameters": dict(structure_case),
        }
        try:
            topology = get_topology(topology_id, **topology_case)
            graph = topology.build_graph()
            row["num_vertices"] = len(graph.vertices)
            row["num_edges"] = sum(len(neighbors) for neighbors in graph.adjacency.values()) // 2
            if max_vertices is not None and len(graph.vertices) > max_vertices:
                row["status"] = "skipped_too_large"
                row["reason"] = f"graph has {len(graph.vertices)} vertices, max_vertices is {max_vertices}"
                rows.append(row)
                continue

            result = compute_exact_structure_connectivity(
                topology_id,
                structure_id,
                max_cut_size=max_cut_size,
                topology_parameters=dict(topology_case),
                structure_parameters=dict(structure_case),
                require_disjoint=require_disjoint,
                max_combinations=max_combinations,
                max_witnesses=max_witnesses,
            )
            result_json = result.to_json()
            if not include_witness:
                result_json.pop("witness", None)
                result_json.pop("witnesses", None)
                result_json.pop("witness_analyses", None)
            row.update(result_json)
        except NotImplementedError as exc:
            row["status"] = "unsupported"
            row["reason"] = str(exc)
        except Exception as exc:
            row["status"] = "error"
            row["error_type"] = type(exc).__name__
            row["reason"] = str(exc)
        rows.append(row)
    return rows


def _parse_values(raw: str) -> tuple[ParameterValue, ...]:
    if ".." in raw:
        start_raw, end_raw = raw.split("..", 1)
        start = int(start_raw)
        end = int(end_raw)
        step = 1 if start <= end else -1
        return tuple(range(start, end + step, step))
    if "," in raw:
        return (_parse_int_tuple(raw),)
    try:
        return (int(raw),)
    except ValueError:
        return (raw,)


def _parse_int_tuple(raw: str) -> tuple[int, ...]:
    try:
        return tuple(int(part) for part in raw.split(",") if part)
    except ValueError as exc:
        raise ValueError(f"invalid integer tuple parameter: {raw}") from exc
