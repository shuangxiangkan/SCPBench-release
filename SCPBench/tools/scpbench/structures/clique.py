from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class CliqueStructure(Structure):
    order: int

    @property
    def id(self) -> str:
        return f"K_{self.order}"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        return [
            StructureCopy(frozenset(vertices))
            for vertices in itertools.combinations(sorted(graph.vertices), self.order)
            if self._is_clique(graph, vertices)
        ]

    def pattern_graph(self) -> Graph:
        names = [f"h{i}" for i in range(self.order)]
        adjacency = {n: frozenset(m for m in names if m != n) for n in names}
        return Graph(frozenset(names), adjacency)

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        vertices = self._vertices_from_data(graph, data, self.order)
        if not self._is_clique(graph, vertices):
            raise ValueError(f"{self.id} vertices must induce a clique")
        return StructureCopy(frozenset(vertices))

    def _is_clique(self, graph: Graph, vertices: tuple[str, ...]) -> bool:
        return all(graph.has_edge(left, right) for left, right in itertools.combinations(vertices, 2))
