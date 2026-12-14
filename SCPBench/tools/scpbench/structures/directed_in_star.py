from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class DirectedInStarStructure(Structure):
    """In-star K1,t with arcs from each of the t leaves into the center
    (the center has outdegree 0 within the star). Copies are subdigraphs
    and are deduplicated by vertex set."""

    leaves: int

    @property
    def id(self) -> str:
        return f"directed_in_star_{self.leaves}"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        copies: list[StructureCopy] = []
        seen: set[frozenset[str]] = set()
        for center in sorted(graph.vertices):
            sources = sorted(graph.in_neighbors(center))
            for chosen in itertools.combinations(sources, self.leaves):
                vertices = frozenset((center, *chosen))
                if vertices not in seen:
                    seen.add(vertices)
                    copies.append(StructureCopy(vertices, center, tuple(chosen)))
        return copies

    def pattern_graph(self) -> Graph:
        leaves = [f"h{i + 1}" for i in range(self.leaves)]
        adjacency = {"h0": frozenset()}
        adjacency.update({leaf: frozenset({"h0"}) for leaf in leaves})
        return Graph(frozenset(adjacency), adjacency, directed=True)

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        center = data.get("center")
        leaves = data.get("leaves")
        if not isinstance(center, str) or not graph.has_vertex(center):
            raise ValueError(f"invalid {self.id} center: {center!r}")
        if not isinstance(leaves, list) or len(leaves) != self.leaves:
            raise ValueError(f"{self.id} requires exactly {self.leaves} leaves")
        if len(set(leaves)) != self.leaves or center in leaves:
            raise ValueError(f"{self.id} center and leaves must be distinct")
        for leaf in leaves:
            if not isinstance(leaf, str) or not graph.has_vertex(leaf):
                raise ValueError(f"invalid {self.id} leaf: {leaf!r}")
            if center not in graph.out_neighbors(leaf):
                raise ValueError(f"{self.id} requires an arc from every leaf into the center")
        return StructureCopy(frozenset((center, *leaves)), center, tuple(leaves))
