from __future__ import annotations

from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class CycleStructure(Structure):
    length: int

    @property
    def id(self) -> str:
        return f"C{self.length}"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        # A copy of C_l in the host graph is any subgraph isomorphic to C_l:
        # a closed sequence of l distinct vertices with consecutive vertices
        # adjacent. Copies are subgraphs, not induced subgraphs, so host
        # chords are allowed. Copies are deduplicated by vertex set because
        # the exact checker deletes vertex sets.
        seen: set[frozenset[str]] = set()
        copies: list[StructureCopy] = []

        def extend(path: list[str], used: set[str]) -> None:
            if len(path) == self.length:
                if graph.has_edge(path[-1], path[0]):
                    vertices = frozenset(path)
                    if vertices not in seen:
                        seen.add(vertices)
                        copies.append(StructureCopy(vertices))
                return
            for nxt in sorted(graph.neighbors(path[-1])):
                # Anchor each cycle at its smallest vertex to limit duplicates.
                if nxt not in used and nxt > path[0]:
                    path.append(nxt)
                    used.add(nxt)
                    extend(path, used)
                    path.pop()
                    used.remove(nxt)

        for start in sorted(graph.vertices):
            extend([start], {start})
        return copies

    def pattern_graph(self) -> Graph:
        names = [f"h{i}" for i in range(self.length)]
        adjacency = {name: set() for name in names}
        for i, name in enumerate(names):
            nxt = names[(i + 1) % self.length]
            adjacency[name].add(nxt)
            adjacency[nxt].add(name)
        return Graph(frozenset(names), {k: frozenset(v) for k, v in adjacency.items()})

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        vertices = self._vertices_from_data(graph, data, self.length)
        ordering = self._find_cycle_ordering(graph, vertices)
        if ordering is None:
            raise ValueError(
                f"{self.id} vertices must contain a spanning cycle as a subgraph"
            )
        return StructureCopy(frozenset(vertices), ordered_vertices=ordering)

    def _is_cycle_sequence(self, graph: Graph, vertices: tuple[str, ...]) -> bool:
        if len(set(vertices)) != self.length:
            return False
        return all(
            graph.has_edge(vertices[i], vertices[(i + 1) % self.length])
            for i in range(self.length)
        )

    def _find_cycle_ordering(self, graph: Graph, vertices: tuple[str, ...]) -> tuple[str, ...] | None:
        # Accept the certificate order when it already forms a cycle;
        # otherwise search for a spanning cycle within the vertex set.
        if self._is_cycle_sequence(graph, vertices):
            return vertices
        pool = set(vertices)
        anchor = min(pool)

        def extend(path: list[str]) -> tuple[str, ...] | None:
            if len(path) == len(pool):
                if graph.has_edge(path[-1], path[0]):
                    return tuple(path)
                return None
            for nxt in sorted(pool - set(path)):
                if graph.has_edge(path[-1], nxt):
                    path.append(nxt)
                    found = extend(path)
                    if found is not None:
                        return found
                    path.pop()
            return None

        return extend([anchor])