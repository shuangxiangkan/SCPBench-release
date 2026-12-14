from __future__ import annotations

import itertools
from dataclasses import dataclass

from .cut import CutEvaluator, connectivity_settings
from .graph import Graph
from .registry import get_structure, get_topology, normalize_parameters
from .structure import StructureCopy
from .substructure import SubstructureOf


CHECKER_VERSION = "scpbench-exact"


@dataclass(frozen=True)
class WitnessAnalysis:
    removed_vertices: tuple[str, ...]
    deleted_vertex_count: int
    remaining_components: tuple[tuple[str, ...], ...]
    component_sizes: tuple[int, ...]
    isolated_vertices: tuple[str, ...]
    smallest_component: tuple[str, ...]
    boundary_vertices: tuple[str, ...]
    removed_boundary_vertices: tuple[str, ...]
    surviving_boundary_vertices: tuple[str, ...]
    copy_overlap_sizes: tuple[tuple[int, ...], ...]

    def to_json(self) -> dict:
        return {
            "removed_vertices": list(self.removed_vertices),
            "deleted_vertex_count": self.deleted_vertex_count,
            "remaining_components": [
                list(component) for component in self.remaining_components
            ],
            "component_sizes": list(self.component_sizes),
            "isolated_vertices": list(self.isolated_vertices),
            "smallest_component": list(self.smallest_component),
            "boundary_vertices": list(self.boundary_vertices),
            "removed_boundary_vertices": list(self.removed_boundary_vertices),
            "surviving_boundary_vertices": list(
                self.surviving_boundary_vertices
            ),
            "copy_overlap_sizes": [
                list(row) for row in self.copy_overlap_sizes
            ],
        }


@dataclass(frozen=True)
class LocalMetricProfile:
    host_vertex_count: int
    minimum_degree: int
    maximum_degree: int
    regular_degree: int | None
    minimum_copy_vertex_count: int | None
    maximum_copy_vertex_count: int | None
    maximum_anchor_boundary_coverage_per_copy: int | None
    connected_boundary_minima: dict[int, int]
    connected_boundary_examples: dict[int, tuple[str, ...]]
    connected_boundary_complete_through_size: int
    connected_sets_checked: int

    def to_json(self) -> dict:
        return {
            "host_vertex_count": self.host_vertex_count,
            "minimum_degree": self.minimum_degree,
            "maximum_degree": self.maximum_degree,
            "regular_degree": self.regular_degree,
            "minimum_copy_vertex_count": self.minimum_copy_vertex_count,
            "maximum_copy_vertex_count": self.maximum_copy_vertex_count,
            "maximum_anchor_boundary_coverage_per_copy": (
                self.maximum_anchor_boundary_coverage_per_copy
            ),
            "connected_boundary_minima": {
                str(size): boundary
                for size, boundary in self.connected_boundary_minima.items()
            },
            "connected_boundary_examples": {
                str(size): list(vertices)
                for size, vertices in self.connected_boundary_examples.items()
            },
            "connected_boundary_complete_through_size": (
                self.connected_boundary_complete_through_size
            ),
            "connected_sets_checked": self.connected_sets_checked,
            "profile_scope": (
                "finite host graph; connected-set boundary search is limited "
                "to the reported complete size"
            ),
        }


@dataclass(frozen=True)
class ExactResult:
    topology: str
    topology_parameters: dict[str, object]
    structure: str
    structure_parameters: dict[str, object]
    exact_value: int | None
    num_copies: int
    checked_combinations: int
    status: str
    witness: tuple[StructureCopy, ...] = ()
    copy_semantics: str = "subgraphs_may_overlap"
    substructure: bool = False
    proven_lower_bound: int = 1
    best_upper_bound: int | None = None
    witnesses: tuple[tuple[StructureCopy, ...], ...] = ()
    witness_analyses: tuple[WitnessAnalysis, ...] = ()
    local_metrics: LocalMetricProfile | None = None

    def __post_init__(self) -> None:
        if self.proven_lower_bound < 1:
            raise ValueError("proven_lower_bound must be positive")
        if (
            self.best_upper_bound is not None
            and self.best_upper_bound < self.proven_lower_bound
        ):
            raise ValueError(
                "best_upper_bound is smaller than proven_lower_bound"
            )
        if self.exact_value is not None and (
            self.proven_lower_bound != self.exact_value
            or self.best_upper_bound != self.exact_value
        ):
            raise ValueError("exact_value must coincide with both bounds")

    def to_json(self) -> dict:
        witnesses = self.witnesses
        if not witnesses and self.witness:
            witnesses = (self.witness,)
        lower = (
            self.exact_value
            if self.exact_value is not None
            else self.proven_lower_bound
        )
        upper = (
            self.exact_value
            if self.exact_value is not None
            else self.best_upper_bound
        )
        return {
            "topology": self.topology,
            "topology_parameters": self.topology_parameters,
            "structure": self.structure,
            "structure_parameters": self.structure_parameters,
            "exact_value": self.exact_value,
            "num_copies": self.num_copies,
            "checked_combinations": self.checked_combinations,
            "status": self.status,
            "copy_semantics": self.copy_semantics,
            "min_component_size": 1,
            "substructure": self.substructure,
            "connectivity_variant": "substructure" if self.substructure else "structure",
            "checker_version": CHECKER_VERSION,
            "witness": [copy.to_certificate_object() for copy in self.witness],
            "proven_lower_bound": lower,
            "best_upper_bound": upper,
            "optimality_gap": (
                None if upper is None else upper - lower
            ),
            "witnesses": [
                [copy.to_certificate_object() for copy in family]
                for family in witnesses
            ],
            "witness_analyses": [
                analysis.to_json() for analysis in self.witness_analyses
            ],
            "local_metrics": (
                None
                if self.local_metrics is None
                else self.local_metrics.to_json()
            ),
        }


def compute_exact_structure_connectivity(
    topology_id: str,
    structure_id: str,
    max_cut_size: int | None = None,
    topology_parameters: dict[str, object] | None = None,
    structure_parameters: dict[str, object] | None = None,
    n: int | None = None,
    require_disjoint: bool = False,
    substructure: bool = False,
    connectivity_type: str | None = None,
    max_combinations: int | None = None,
    max_witnesses: int = 1,
) -> ExactResult:
    if max_witnesses < 1:
        raise ValueError("max_witnesses must be at least 1")
    topology_parameters = normalize_parameters(dict(topology_parameters or {}))
    structure_parameters = normalize_parameters(dict(structure_parameters or {}))
    if connectivity_type is not None:
        if substructure:
            raise ValueError(
                "connectivity_type cannot be combined with substructure"
            )
        settings = connectivity_settings(connectivity_type)
        substructure = settings.substructure
    if n is not None:
        topology_parameters.setdefault("n", n)
    topology = get_topology(topology_id, **topology_parameters)
    structure = get_structure(structure_id, **structure_parameters)
    if substructure:
        # kappa_s: every copy may be any connected subgraph of H, not H itself.
        structure = SubstructureOf(structure)
    graph = topology.build_graph()
    copies = structure.enumerate_copies(graph)

    bits = CutEvaluator(graph)
    masks = [bits.mask_of(copy.vertices) for copy in copies]
    sizes = [bin(mask).count("1") for mask in masks]
    local_metrics = _local_metric_profile(graph, bits, masks)
    heuristic = _greedy_isolation_witness(
        graph,
        bits,
        masks,
        require_disjoint=require_disjoint,
    )
    best_upper_bound = None if heuristic is None else len(heuristic)
    best_upper_witness = (
        ()
        if heuristic is None
        else tuple(copies[index] for index in heuristic)
    )

    checked = 0
    upper = max_cut_size if max_cut_size is not None else len(copies)
    if best_upper_bound is not None:
        upper = min(upper, best_upper_bound)
    if require_disjoint:
        semantics = "vertex_disjoint_subgraphs"
    elif substructure:
        semantics = "connected_subgraphs_of_H_may_overlap"
    else:
        semantics = "subgraphs_may_overlap"

    for size in range(1, upper + 1):
        combinations = itertools.combinations(range(len(copies)), size)
        for combo in combinations:
            if max_combinations is not None and checked >= max_combinations:
                if best_upper_bound == size:
                    return _exact_result(
                        topology_id=topology_id,
                        topology_parameters=topology_parameters,
                        structure_id=structure_id,
                        structure_parameters=structure_parameters,
                        copies=copies,
                        graph=graph,
                        bits=bits,
                        checked=checked,
                        semantics=semantics,
                        substructure=substructure,
                        witness_indices=(heuristic,),
                        exact_value=size,
                        local_metrics=local_metrics,
                    )
                return _incomplete_result(
                    topology_id=topology_id,
                    topology_parameters=topology_parameters,
                    structure_id=structure_id,
                    structure_parameters=structure_parameters,
                    num_copies=len(copies),
                    checked=checked,
                    status="budget_exhausted",
                    semantics=semantics,
                    substructure=substructure,
                    proven_lower_bound=size,
                    best_upper_bound=best_upper_bound,
                    best_upper_witness=best_upper_witness,
                    graph=graph,
                    bits=bits,
                    local_metrics=local_metrics,
                )
            checked += 1
            if not _is_cut_combo(
                combo,
                bits,
                masks,
                sizes,
                require_disjoint=require_disjoint,
            ):
                continue
            witness_indices = [combo]
            if max_witnesses > 1:
                for extra in combinations:
                    if (
                        max_combinations is not None
                        and checked >= max_combinations
                    ):
                        break
                    checked += 1
                    if _is_cut_combo(
                        extra,
                        bits,
                        masks,
                        sizes,
                        require_disjoint=require_disjoint,
                    ):
                        witness_indices.append(extra)
                        if len(witness_indices) >= max_witnesses:
                            break
            return _exact_result(
                topology_id=topology_id,
                topology_parameters=topology_parameters,
                structure_id=structure_id,
                structure_parameters=structure_parameters,
                copies=copies,
                graph=graph,
                bits=bits,
                checked=checked,
                semantics=semantics,
                substructure=substructure,
                witness_indices=tuple(witness_indices),
                exact_value=size,
                local_metrics=local_metrics,
            )

    proven_lower_bound = upper + 1
    if (
        best_upper_bound is not None
        and best_upper_bound == proven_lower_bound
    ):
        return _exact_result(
            topology_id=topology_id,
            topology_parameters=topology_parameters,
            structure_id=structure_id,
            structure_parameters=structure_parameters,
            copies=copies,
            graph=graph,
            bits=bits,
            checked=checked,
            semantics=semantics,
            substructure=substructure,
            witness_indices=(heuristic,),
            exact_value=best_upper_bound,
            local_metrics=local_metrics,
        )
    return _incomplete_result(
        topology_id=topology_id,
        topology_parameters=topology_parameters,
        structure_id=structure_id,
        structure_parameters=structure_parameters,
        num_copies=len(copies),
        checked=checked,
        status="not_found",
        semantics=semantics,
        substructure=substructure,
        proven_lower_bound=proven_lower_bound,
        best_upper_bound=best_upper_bound,
        best_upper_witness=best_upper_witness,
        graph=graph,
        bits=bits,
        local_metrics=local_metrics,
    )


def _is_cut_combo(
    combo: tuple[int, ...],
    bits: CutEvaluator,
    masks: list[int],
    sizes: list[int],
    *,
    require_disjoint: bool,
) -> bool:
    removed = 0
    if require_disjoint:
        total = 0
        for index in combo:
            removed |= masks[index]
            total += sizes[index]
        if removed.bit_count() != total:
            return False
    else:
        for index in combo:
            removed |= masks[index]
    return bits.is_valid_removal(removed)


def _greedy_isolation_witness(
    graph: Graph,
    bits: CutEvaluator,
    masks: list[int],
    *,
    require_disjoint: bool,
) -> tuple[int, ...] | None:
    best: tuple[int, ...] | None = None
    for anchor_index, _anchor in enumerate(bits.order):
        anchor_bit = 1 << anchor_index
        required = bits.out[anchor_index]
        if graph.directed:
            required |= bits.inc[anchor_index]
        if required == 0:
            continue
        available = [
            index
            for index, mask in enumerate(masks)
            if not mask & anchor_bit and mask & required
        ]
        selected: list[int] = []
        removed = 0
        uncovered = required
        while uncovered:
            choices = [
                index
                for index in available
                if index not in selected
                and (
                    not require_disjoint
                    or not (masks[index] & removed)
                )
                and masks[index] & uncovered
            ]
            if not choices:
                break
            chosen = min(
                choices,
                key=lambda index: (
                    -(masks[index] & uncovered).bit_count(),
                    masks[index].bit_count(),
                    index,
                ),
            )
            selected.append(chosen)
            removed |= masks[chosen]
            uncovered &= ~masks[chosen]
        if (
            uncovered
            or not selected
            or not bits.is_valid_removal(removed)
        ):
            continue
        candidate = tuple(selected)
        if best is None or (len(candidate), candidate) < (len(best), best):
            best = candidate
    return best


def _exact_result(
    *,
    topology_id: str,
    topology_parameters: dict[str, object],
    structure_id: str,
    structure_parameters: dict[str, object],
    copies: list[StructureCopy],
    graph: Graph,
    bits: CutEvaluator,
    checked: int,
    semantics: str,
    substructure: bool,
    witness_indices: tuple[tuple[int, ...] | None, ...],
    exact_value: int,
    local_metrics: LocalMetricProfile,
) -> ExactResult:
    families = tuple(
        tuple(copies[index] for index in indices)
        for indices in witness_indices
        if indices is not None
    )
    first = families[0] if families else ()
    analyses = tuple(
        _analyze_witness(graph, bits, family) for family in families
    )
    return ExactResult(
        topology=topology_id,
        topology_parameters=topology_parameters,
        structure=structure_id,
        structure_parameters=structure_parameters,
        exact_value=exact_value,
        num_copies=len(copies),
        checked_combinations=checked,
        status="exact",
        witness=first,
        copy_semantics=semantics,
        substructure=substructure,
        proven_lower_bound=exact_value,
        best_upper_bound=exact_value,
        witnesses=families,
        witness_analyses=analyses,
        local_metrics=local_metrics,
    )


def _incomplete_result(
    *,
    topology_id: str,
    topology_parameters: dict[str, object],
    structure_id: str,
    structure_parameters: dict[str, object],
    num_copies: int,
    checked: int,
    status: str,
    semantics: str,
    substructure: bool,
    proven_lower_bound: int,
    best_upper_bound: int | None,
    best_upper_witness: tuple[StructureCopy, ...],
    graph: Graph,
    bits: CutEvaluator,
    local_metrics: LocalMetricProfile,
) -> ExactResult:
    witnesses = (best_upper_witness,) if best_upper_witness else ()
    analyses = tuple(
        _analyze_witness(graph, bits, family) for family in witnesses
    )
    return ExactResult(
        topology=topology_id,
        topology_parameters=topology_parameters,
        structure=structure_id,
        structure_parameters=structure_parameters,
        exact_value=None,
        num_copies=num_copies,
        checked_combinations=checked,
        status=status,
        witness=best_upper_witness,
        copy_semantics=semantics,
        substructure=substructure,
        proven_lower_bound=proven_lower_bound,
        best_upper_bound=best_upper_bound,
        witnesses=witnesses,
        witness_analyses=analyses,
        local_metrics=local_metrics,
    )


def _analyze_witness(
    graph: Graph,
    bits: CutEvaluator,
    family: tuple[StructureCopy, ...],
) -> WitnessAnalysis:
    removed = frozenset(
        vertex for copy in family for vertex in copy.vertices
    )
    components = tuple(
        sorted(
            (
                tuple(sorted(component))
                for component in bits.component_vertex_sets(removed)
            ),
            key=lambda component: (len(component), component),
        )
    )
    smallest = components[0] if components else ()
    smallest_set = set(smallest)
    boundary: set[str] = set()
    for vertex in smallest:
        boundary.update(graph.out_neighbors(vertex) - smallest_set)
        if graph.directed:
            boundary.update(graph.in_neighbors(vertex) - smallest_set)
    removed_boundary = boundary & removed
    surviving_boundary = boundary - removed
    copy_vertices = [set(copy.vertices) for copy in family]
    overlaps = tuple(
        tuple(len(left & right) for right in copy_vertices)
        for left in copy_vertices
    )
    return WitnessAnalysis(
        removed_vertices=tuple(sorted(removed)),
        deleted_vertex_count=len(removed),
        remaining_components=components,
        component_sizes=tuple(len(component) for component in components),
        isolated_vertices=tuple(
            component[0] for component in components if len(component) == 1
        ),
        smallest_component=smallest,
        boundary_vertices=tuple(sorted(boundary)),
        removed_boundary_vertices=tuple(sorted(removed_boundary)),
        surviving_boundary_vertices=tuple(sorted(surviving_boundary)),
        copy_overlap_sizes=overlaps,
    )


def _local_metric_profile(
    graph: Graph,
    bits: CutEvaluator,
    copy_masks: list[int],
    *,
    max_connected_size: int = 3,
    max_connected_sets: int = 100_000,
) -> LocalMetricProfile:
    neighbor_masks = [
        bits.out[index] | (bits.inc[index] if graph.directed else 0)
        for index in range(len(bits.order))
    ]
    degrees = [mask.bit_count() for mask in neighbor_masks]
    minimum_degree = min(degrees, default=0)
    maximum_degree = max(degrees, default=0)
    regular_degree = (
        minimum_degree
        if minimum_degree == maximum_degree
        else None
    )
    copy_sizes = [mask.bit_count() for mask in copy_masks]
    maximum_coverage: int | None = None
    if copy_masks:
        maximum_coverage = 0
        for anchor_index, neighbors in enumerate(neighbor_masks):
            anchor = 1 << anchor_index
            for copy_mask in copy_masks:
                if copy_mask & anchor:
                    continue
                maximum_coverage = max(
                    maximum_coverage,
                    (neighbors & copy_mask).bit_count(),
                )

    minima: dict[int, int] = {}
    examples: dict[int, tuple[str, ...]] = {}
    checked = 0
    complete_through = 0
    current = {
        frozenset((index,)) for index in range(len(bits.order))
    }
    largest = min(max_connected_size, max(0, len(bits.order) - 1))
    for size in range(1, largest + 1):
        if len(current) > max_connected_sets:
            break
        best_boundary: int | None = None
        best_vertices: tuple[str, ...] = ()
        for vertices in current:
            vertex_mask = sum(1 << index for index in vertices)
            boundary_mask = 0
            for index in vertices:
                boundary_mask |= neighbor_masks[index]
            boundary_mask &= ~vertex_mask
            outside_mask = bits.full & ~(vertex_mask | boundary_mask)
            if outside_mask == 0:
                continue
            boundary_size = boundary_mask.bit_count()
            rendered = tuple(
                sorted(bits.order[index] for index in vertices)
            )
            if (
                best_boundary is None
                or (boundary_size, rendered)
                < (best_boundary, best_vertices)
            ):
                best_boundary = boundary_size
                best_vertices = rendered
        checked += len(current)
        if best_boundary is not None:
            minima[size] = best_boundary
            examples[size] = best_vertices
        complete_through = size
        if size == largest:
            break

        following: set[frozenset[int]] = set()
        overflow = False
        for vertices in current:
            expansion = 0
            for index in vertices:
                expansion |= neighbor_masks[index]
            for index in range(len(bits.order)):
                if not expansion & (1 << index) or index in vertices:
                    continue
                following.add(vertices | {index})
                if len(following) > max_connected_sets:
                    overflow = True
                    break
            if overflow:
                break
        if overflow:
            break
        current = following

    return LocalMetricProfile(
        host_vertex_count=len(bits.order),
        minimum_degree=minimum_degree,
        maximum_degree=maximum_degree,
        regular_degree=regular_degree,
        minimum_copy_vertex_count=min(copy_sizes, default=None),
        maximum_copy_vertex_count=max(copy_sizes, default=None),
        maximum_anchor_boundary_coverage_per_copy=maximum_coverage,
        connected_boundary_minima=minima,
        connected_boundary_examples=examples,
        connected_boundary_complete_through_size=complete_through,
        connected_sets_checked=checked,
    )
