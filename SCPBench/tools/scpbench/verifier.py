from __future__ import annotations

from dataclasses import dataclass

from .cut import CutEvaluator, connectivity_settings
from .registry import get_structure, get_topology
from .substructure import SubstructureOf


class VerificationError(Exception):
    pass


@dataclass(frozen=True)
class VerificationResult:
    benchmark_id: str
    structure_count: int
    removed_vertices: int
    connectivity_type: str = "structure"


def verify_certificate(certificate: dict) -> VerificationResult:
    graph_spec = certificate.get("graph", {})
    if not isinstance(graph_spec, dict):
        raise VerificationError("graph must be an object")
    topology_id = graph_spec.get("family")
    if not isinstance(topology_id, str):
        raise VerificationError("graph.family must be a string")

    topology_parameters = _parameters(
        certificate.get("topology_parameters", graph_spec.get("parameters", {})),
        "topology_parameters",
    )
    legacy_n = graph_spec.get("n")
    if legacy_n is not None:
        if not isinstance(legacy_n, int):
            raise VerificationError("graph.n must be an integer")
        if "n" in topology_parameters and topology_parameters["n"] != legacy_n:
            raise VerificationError("graph.n conflicts with topology_parameters.n")
        topology_parameters["n"] = legacy_n

    fault_structure = certificate.get("fault_structure")
    if not isinstance(fault_structure, str):
        raise VerificationError("fault_structure must be a string")
    structure_parameters = _parameters(
        certificate.get("structure_parameters", {}),
        "structure_parameters",
    )

    connectivity_type = certificate.get("connectivity_type", "structure")
    if not isinstance(connectivity_type, str):
        raise VerificationError("connectivity_type must be a string")
    try:
        settings = connectivity_settings(connectivity_type)
        topology = get_topology(topology_id, **topology_parameters)
        structure = get_structure(fault_structure, **structure_parameters)
        if settings.substructure:
            structure = SubstructureOf(structure)
        graph = topology.build_graph()
    except (TypeError, ValueError, NotImplementedError) as exc:
        raise VerificationError(str(exc)) from exc

    require_disjoint = certificate.get("require_disjoint", False)
    if not isinstance(require_disjoint, bool):
        raise VerificationError("require_disjoint must be a boolean")

    structures = certificate.get("structures")
    if not isinstance(structures, list) or not structures:
        raise VerificationError("certificate.structures must be a non-empty list")

    removed: set[str] = set()
    copies = []
    for item in structures:
        if not isinstance(item, dict):
            raise VerificationError("each structure must be an object")
        try:
            copy = structure.validate_copy(graph, item)
        except (TypeError, ValueError, NotImplementedError) as exc:
            raise VerificationError(str(exc)) from exc
        overlap = removed & set(copy.vertices)
        if require_disjoint and overlap:
            raise VerificationError(
                f"structures are not pairwise vertex-disjoint; overlap={sorted(overlap)}"
            )
        copies.append(copy)
        removed.update(copy.vertices)

    claimed_count = certificate.get("claimed_structure_count")
    if claimed_count is not None and claimed_count != len(copies):
        raise VerificationError(
            f"claimed_structure_count={claimed_count}, actual={len(copies)}"
        )

    evaluator = CutEvaluator(graph)
    if not evaluator.is_valid_vertex_removal(removed):
        if not graph.vertices - removed:
            raise VerificationError("removing all vertices does not form a structure cut")
        raise VerificationError(
            f"remaining graph does not satisfy the {connectivity_type} cut criterion"
        )

    components = evaluator.component_vertex_sets(removed)
    isolated_vertex = certificate.get("isolated_vertex")
    separated_component = certificate.get("separated_component")

    if isolated_vertex is not None:
        if not isinstance(isolated_vertex, str) or not graph.has_vertex(isolated_vertex):
            raise VerificationError(f"invalid isolated_vertex: {isolated_vertex!r}")
        if {isolated_vertex} not in components:
            raise VerificationError(
                f"isolated_vertex is not a singleton component: {isolated_vertex!r}"
            )
    elif separated_component is not None:
        if not isinstance(separated_component, list) or not separated_component:
            raise VerificationError("separated_component must be a non-empty list")
        component = set(separated_component)
        if not all(isinstance(vertex, str) and graph.has_vertex(vertex) for vertex in component):
            raise VerificationError("separated_component contains invalid vertices")
        if component & removed:
            raise VerificationError("separated_component contains deleted vertices")
        if component not in components:
            raise VerificationError(
                "separated_component is not exactly one component after deletion"
            )

    benchmark_id = certificate.get("benchmark_id", "<unknown>")
    return VerificationResult(
        str(benchmark_id),
        len(copies),
        len(removed),
        connectivity_type,
    )


def _parameters(value: object, field: str) -> dict[str, object]:
    if not isinstance(value, dict):
        raise VerificationError(f"{field} must be an object")
    return {str(key): _normalize_parameter(item) for key, item in value.items()}


def _normalize_parameter(value: object) -> object:
    if isinstance(value, list):
        return tuple(_normalize_parameter(item) for item in value)
    if isinstance(value, dict):
        return {str(key): _normalize_parameter(item) for key, item in value.items()}
    return value
