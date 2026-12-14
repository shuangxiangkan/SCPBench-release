from __future__ import annotations

from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class PathStructure(Structure):
    order: int

    @property
    def id(self) -> str:
        return f"P_{self.order}"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        # A copy of P_l in the host graph is any subgraph isomorphic to P_l:
        # a sequence of l distinct vertices with consecutive vertices
        # adjacent. Copies are subgraphs, not induced subgraphs, so host
        # chords between non-consecutive path vertices are allowed. Copies
        # are deduplicated by vertex set because the exact checker deletes
        # vertex sets.
        if self.order == 1:
            return [StructureCopy(frozenset((v,))) for v in sorted(graph.vertices)]
        seen: set[frozenset[str]] = set()
        copies: list[StructureCopy] = []

        def extend(path: list[str], used: set[str]) -> None:
            if len(path) == self.order:
                vertices = frozenset(path)
                if vertices not in seen:
                    seen.add(vertices)
                    copies.append(StructureCopy(vertices))
                return
            for nxt in sorted(graph.neighbors(path[-1])):
                if nxt not in used:
                    path.append(nxt)
                    used.add(nxt)
                    extend(path, used)
                    path.pop()
                    used.remove(nxt)

        for start in sorted(graph.vertices):
            extend([start], {start})
        return copies

    def pattern_graph(self) -> Graph:
        names = [f"h{i}" for i in range(self.order)]
        adjacency = {name: set() for name in names}
        for left, right in zip(names, names[1:]):
            adjacency[left].add(right)
            adjacency[right].add(left)
        return Graph(frozenset(names), {k: frozenset(v) for k, v in adjacency.items()})

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        vertices = self._vertices_from_data(graph, data, self.order)
        ordering = self._find_path_ordering(graph, vertices)
        if ordering is None:
            raise ValueError(
                f"{self.id} vertices must contain a spanning path as a subgraph"
            )
        return StructureCopy(frozenset(vertices), ordered_vertices=ordering)

    def _is_path_sequence(self, graph: Graph, vertices: tuple[str, ...]) -> bool:
        if self.order == 1:
            return True
        if len(set(vertices)) != self.order:
            return False
        return all(
            graph.has_edge(vertices[i], vertices[i + 1]) for i in range(self.order - 1)
        )

    def _find_path_ordering(self, graph: Graph, vertices: tuple[str, ...]) -> tuple[str, ...] | None:
        # Accept the certificate order when it already forms a path;
        # otherwise search for a spanning path within the vertex set.
        if self._is_path_sequence(graph, vertices):
            return vertices
        pool = set(vertices)

        def extend(path: list[str]) -> tuple[str, ...] | None:
            if len(path) == len(pool):
                return tuple(path)
            for nxt in sorted(pool - set(path)):
                if graph.has_edge(path[-1], nxt):
                    path.append(nxt)
                    found = extend(path)
                    if found is not None:
                        return found
                    path.pop()
            return None

        for start in sorted(pool):
            found = extend([start])
            if found is not None:
                return found
        return None
