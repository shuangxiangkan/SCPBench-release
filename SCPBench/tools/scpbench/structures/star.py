from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class StarStructure(Structure):
    leaves: int

    @property
    def id(self) -> str:
        return f"K_1,{self.leaves}"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        # A copy of K_1,m in the host graph is any subgraph isomorphic to
        # K_1,m: one center plus m distinct neighbors. Copies are subgraphs,
        # not induced subgraphs, so host edges between leaves are allowed.
        copies: list[StructureCopy] = []
        seen: set[tuple[str, ...]] = set()
        for center in sorted(graph.vertices):
            neighbors = sorted(graph.neighbors(center))
            for leaves in itertools.combinations(neighbors, self.leaves):
                vertices = frozenset((center, *leaves))
                key = tuple(sorted(vertices))
                if key not in seen:
                    seen.add(key)
                    copies.append(StructureCopy(vertices, center, tuple(leaves)))
        return copies

    def pattern_graph(self) -> Graph:
        leaves = [f"h{i + 1}" for i in range(self.leaves)]
        adjacency = {"h0": frozenset(leaves)}
        adjacency.update({leaf: frozenset({"h0"}) for leaf in leaves})
        return Graph(frozenset(adjacency), adjacency)

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        center = data.get("center")
        leaves = data.get("leaves")
        vertices = data.get("vertices")
        if not isinstance(center, str) or not graph.has_vertex(center):
            raise ValueError(f"invalid {self.id} center: {center!r}")
        if not isinstance(leaves, list) or len(leaves) != self.leaves:
            raise ValueError(f"{self.id} copy must have exactly {self.leaves} leaves")
        if not all(isinstance(leaf, str) and graph.has_vertex(leaf) for leaf in leaves):
            raise ValueError(f"invalid {self.id} leaves: {leaves!r}")
        expected_vertices = frozenset((center, *leaves))
        if len(expected_vertices) != self.leaves + 1:
            raise ValueError(f"{self.id} copy repeats vertices")
        if vertices is not None and frozenset(vertices) != expected_vertices:
            raise ValueError("structure.vertices must equal center union leaves")
        for leaf in leaves:
            if not graph.has_edge(center, leaf):
                raise ValueError(f"{self.id} center {center!r} is not adjacent to {leaf!r}")
        return StructureCopy(expected_vertices, center, tuple(leaves))
