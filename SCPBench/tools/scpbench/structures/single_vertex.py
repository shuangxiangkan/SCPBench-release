from __future__ import annotations

from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class SingleVertexStructure(Structure):
    id: str = "K_1"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        return [StructureCopy(frozenset({vertex})) for vertex in sorted(graph.vertices)]

    def pattern_graph(self) -> Graph:
        return Graph(frozenset({"h0"}), {"h0": frozenset()})

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        vertices = data.get("vertices")
        if not isinstance(vertices, list) or len(vertices) != 1:
            raise ValueError("K_1 copy must contain exactly one vertex")
        vertex = vertices[0]
        if not isinstance(vertex, str) or not graph.has_vertex(vertex):
            raise ValueError(f"invalid K_1 vertex: {vertex!r}")
        return StructureCopy(frozenset({vertex}))
