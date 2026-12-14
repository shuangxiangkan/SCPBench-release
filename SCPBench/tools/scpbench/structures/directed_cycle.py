from __future__ import annotations

from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class DirectedCycleStructure(Structure):
    """Directed cycle C_l: arcs v1 -> v2 -> ... -> vl -> v1. Copies are
    subdigraphs and are deduplicated by vertex set."""

    length: int

    @property
    def id(self) -> str:
        return f"directed_cycle_{self.length}"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        seen: set[frozenset[str]] = set()
        copies: list[StructureCopy] = []

        def extend(path: list[str], used: set[str]) -> None:
            if len(path) == self.length:
                if path[0] in graph.out_neighbors(path[-1]):
                    vertices = frozenset(path)
                    if vertices not in seen:
                        seen.add(vertices)
                        copies.append(StructureCopy(vertices, ordered_vertices=tuple(path)))
                return
            for nxt in sorted(graph.out_neighbors(path[-1])):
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
        adjacency = {n: set() for n in names}
        for i, name in enumerate(names):
            adjacency[name].add(names[(i + 1) % self.length])
        return Graph(frozenset(names), {k: frozenset(v) for k, v in adjacency.items()}, directed=True)

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        vertices = self._vertices_from_data(graph, data, self.length)
        if all(
            vertices[(i + 1) % self.length] in graph.out_neighbors(vertices[i])
            for i in range(self.length)
        ):
            return StructureCopy(frozenset(vertices), ordered_vertices=vertices)
        ordered = self._find_cycle(graph, frozenset(vertices))
        if ordered is None:
            raise ValueError(f"{self.id} vertices must contain a spanning directed cycle")
        return StructureCopy(frozenset(vertices), ordered_vertices=ordered)

    def _find_cycle(self, graph: Graph, selected: frozenset[str]) -> tuple[str, ...] | None:
        def extend(path: list[str]) -> tuple[str, ...] | None:
            if len(path) == self.length:
                return tuple(path) if path[0] in graph.out_neighbors(path[-1]) else None
            for nxt in sorted(graph.out_neighbors(path[-1]) & selected):
                if nxt not in path:
                    result = extend(path + [nxt])
                    if result is not None:
                        return result
            return None

        for start in sorted(selected):
            result = extend([start])
            if result is not None:
                return result
        return None
