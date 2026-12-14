"""Generic substructure (kappa_s) support.

Structure connectivity kappa(G; H) deletes copies of H itself. *Substructure*
connectivity kappa_s(G; H) is the same minimisation, except each element of the
cut may be a copy of *any connected subgraph of H* -- so smaller, cheaper pieces
are allowed, and kappa_s(G; H) <= kappa(G; H) always.

Nothing here is specialised to stars, paths or cycles. The layer works for an
arbitrary H:

  1. ask the recognizer for its pattern graph H (`Structure.pattern_graph()`),
  2. enumerate the connected subgraphs of H, deduplicated up to isomorphism,
  3. enumerate copies of each pattern in the host graph by generic subgraph
     isomorphism, and union the resulting vertex sets.

Copies are subgraphs, not induced subgraphs, and they may overlap -- the same
two semantics the structure checker uses (see `exact.py`). Vertex sets are what
the checker deletes, so copies are deduplicated by vertex set.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass

from .graph import Graph
from .structure import Structure, StructureCopy


def _edges_of(pattern: Graph) -> list[tuple[str, str]]:
    edges = []
    for tail in sorted(pattern.vertices):
        for head in sorted(pattern.adjacency[tail]):
            if pattern.directed or tail < head:
                edges.append((tail, head))
    return edges


def _graph_from_edges(edges: list[tuple[str, str]], directed: bool) -> Graph:
    adjacency: dict[str, set[str]] = {}
    for tail, head in edges:
        adjacency.setdefault(tail, set()).add(head)
        adjacency.setdefault(head, set())
        if not directed:
            adjacency[head].add(tail)
    return Graph(frozenset(adjacency), {k: frozenset(v) for k, v in adjacency.items()}, directed)


def _is_weakly_connected(graph: Graph) -> bool:
    if not graph.vertices:
        return False
    undirected: dict[str, set[str]] = {v: set() for v in graph.vertices}
    for tail in graph.vertices:
        for head in graph.adjacency[tail]:
            undirected[tail].add(head)
            undirected[head].add(tail)
    start = next(iter(graph.vertices))
    seen = {start}
    stack = [start]
    while stack:
        for nxt in undirected[stack.pop()]:
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen == graph.vertices


def _degree_signature(graph: Graph) -> tuple:
    if graph.directed:
        indeg = {v: 0 for v in graph.vertices}
        for tail in graph.vertices:
            for head in graph.adjacency[tail]:
                indeg[head] += 1
        return tuple(sorted((len(graph.adjacency[v]), indeg[v]) for v in graph.vertices))
    return tuple(sorted(len(graph.adjacency[v]) for v in graph.vertices))


def _isomorphic(left: Graph, right: Graph) -> bool:
    if len(left.vertices) != len(right.vertices):
        return False
    if _degree_signature(left) != _degree_signature(right):
        return False
    left_order = sorted(left.vertices)
    for image in itertools.permutations(sorted(right.vertices)):
        mapping = dict(zip(left_order, image))
        if all(
            {mapping[h] for h in left.adjacency[v]} == right.adjacency[mapping[v]]
            for v in left_order
        ):
            return True
    return False


def connected_subgraph_patterns(pattern: Graph) -> list[Graph]:
    """Every connected subgraph of H, deduplicated up to isomorphism.

    A subgraph of H picks a subset of H's edges (plus, in the single-vertex
    case, one bare vertex). A connected subgraph on 2 or more vertices has no
    isolated vertex, so it is exactly the vertex set spanned by its edges --
    which makes the enumeration a sweep over edge subsets.
    """
    directed = pattern.directed
    single = Graph(frozenset({"s0"}), {"s0": frozenset()}, directed)
    found: list[Graph] = [single]

    edges = _edges_of(pattern)
    for size in range(1, len(edges) + 1):
        for subset in itertools.combinations(edges, size):
            candidate = _graph_from_edges(list(subset), directed)
            if not _is_weakly_connected(candidate):
                continue
            if not any(_isomorphic(candidate, known) for known in found):
                found.append(candidate)
    return found


def _match_order(pattern: Graph) -> list[str]:
    """Order the pattern's vertices so each one after the first touches an
    earlier one, which lets the search extend a partial map along an edge."""
    neighbours: dict[str, set[str]] = {v: set() for v in pattern.vertices}
    for tail in pattern.vertices:
        for head in pattern.adjacency[tail]:
            neighbours[tail].add(head)
            neighbours[head].add(tail)
    remaining = set(pattern.vertices)
    start = min(remaining, key=lambda v: (-len(neighbours[v]), v))
    order = [start]
    remaining.remove(start)
    while remaining:
        reachable = [v for v in remaining if neighbours[v] & set(order)]
        pool = reachable or list(remaining)
        nxt = min(pool, key=lambda v: (-len(neighbours[v] & set(order)), v))
        order.append(nxt)
        remaining.remove(nxt)
    return order


def enumerate_pattern_copies(host: Graph, pattern: Graph) -> set[frozenset[str]]:
    """Vertex sets of all subgraphs of `host` isomorphic to `pattern`."""
    order = _match_order(pattern)
    results: set[frozenset[str]] = set()
    host_vertices = sorted(host.vertices)

    def compatible(pattern_vertex: str, host_vertex: str, mapping: dict[str, str]) -> bool:
        for mapped, image in mapping.items():
            if pattern.has_edge(pattern_vertex, mapped) and not host.has_edge(host_vertex, image):
                return False
            if pattern.has_edge(mapped, pattern_vertex) and not host.has_edge(image, host_vertex):
                return False
        return True

    def extend(index: int, mapping: dict[str, str], used: set[str]) -> None:
        if index == len(order):
            results.add(frozenset(mapping.values()))
            return
        current = order[index]
        for candidate in host_vertices:
            if candidate in used:
                continue
            if not compatible(current, candidate, mapping):
                continue
            mapping[current] = candidate
            used.add(candidate)
            extend(index + 1, mapping, used)
            used.discard(candidate)
            del mapping[current]

    extend(0, {}, set())
    return results


@dataclass(frozen=True)
class SubstructureOf(Structure):
    """kappa_s view of a structure: copies of any connected subgraph of H."""

    base: Structure

    @property
    def id(self) -> str:
        return f"sub({self.base.id})"

    def pattern_graph(self) -> Graph:
        return self.base.pattern_graph()

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        vertex_sets: set[frozenset[str]] = set()
        for pattern in connected_subgraph_patterns(self.base.pattern_graph()):
            vertex_sets |= enumerate_pattern_copies(graph, pattern)
        return [StructureCopy(vertices) for vertices in sorted(vertex_sets, key=lambda s: (len(s), sorted(s)))]

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        vertices = data.get("vertices")
        if not isinstance(vertices, list) or not vertices:
            raise ValueError(f"{self.id} copy must list its vertices")
        if not all(isinstance(v, str) and graph.has_vertex(v) for v in vertices):
            raise ValueError(f"invalid {self.id} vertices: {vertices!r}")
        wanted = frozenset(vertices)
        for pattern in connected_subgraph_patterns(self.base.pattern_graph()):
            if len(pattern.vertices) != len(wanted):
                continue
            if wanted in enumerate_pattern_copies(graph, pattern):
                return StructureCopy(wanted)
        raise ValueError(f"{sorted(wanted)} is not a copy of any connected subgraph of {self.base.id}")
