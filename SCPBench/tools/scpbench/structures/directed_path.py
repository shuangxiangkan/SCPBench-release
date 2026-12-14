from __future__ import annotations

from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class DirectedPathStructure(Structure):
    """Directed path P_l: arcs v1 -> v2 -> ... -> vl. Copies are
    subdigraphs (extra host arcs among the vertices are allowed) and are
    deduplicated by vertex set."""

    order: int

    @property
    def id(self) -> str:
        return f"directed_path_{self.order}"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        if self.order == 1:
            return [StructureCopy(frozenset((v,))) for v in sorted(graph.vertices)]
        seen: set[frozenset[str]] = set()
        copies: list[StructureCopy] = []

        def extend(path: list[str], used: set[str]) -> None:
            if len(path) == self.order:
                vertices = frozenset(path)
                if vertices not in seen:
                    seen.add(vertices)
                    copies.append(StructureCopy(vertices, ordered_vertices=tuple(path)))
                return
            for nxt in sorted(graph.out_neighbors(path[-1])):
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
        adjacency = {n: set() for n in names}
        for left, right in zip(names, names[1:]):
            adjacency[left].add(right)
        return Graph(frozenset(names), {k: frozenset(v) for k, v in adjacency.items()}, directed=True)

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        vertices = self._vertices_from_data(graph, data, self.order)
        if self.order == 1 or all(
            vertices[i + 1] in graph.out_neighbors(vertices[i]) for i in range(self.order - 1)
        ):
            return StructureCopy(frozenset(vertices), ordered_vertices=vertices)
        ordered = self._find_path(graph, frozenset(vertices))
        if ordered is None:
            raise ValueError(f"{self.id} vertices must contain a spanning directed path")
        return StructureCopy(frozenset(vertices), ordered_vertices=ordered)

    def _find_path(self, graph: Graph, selected: frozenset[str]) -> tuple[str, ...] | None:
        def extend(path: list[str]) -> tuple[str, ...] | None:
            if len(path) == self.order:
                return tuple(path)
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
