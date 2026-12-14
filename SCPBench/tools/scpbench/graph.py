from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Graph:
    vertices: frozenset[str]
    adjacency: dict[str, frozenset[str]]
    directed: bool = False

    def neighbors(self, vertex: str) -> frozenset[str]:
        return self.adjacency[vertex]

    def out_neighbors(self, vertex: str) -> frozenset[str]:
        return self.adjacency[vertex]

    def in_neighbors(self, vertex: str) -> frozenset[str]:
        return frozenset(v for v in self.vertices if vertex in self.adjacency[v])

    def has_vertex(self, vertex: str) -> bool:
        return vertex in self.vertices

    def has_edge(self, left: str, right: str) -> bool:
        return right in self.adjacency.get(left, frozenset())

    def connected_components_after_removing(self, removed: set[str]) -> list[set[str]]:
        from .cut import CutEvaluator

        return CutEvaluator(self).component_vertex_sets(removed)

    def is_disconnected_or_trivial_after_removing(self, removed: set[str]) -> bool:
        from .cut import CutEvaluator

        return CutEvaluator(self).is_valid_vertex_removal(removed)
