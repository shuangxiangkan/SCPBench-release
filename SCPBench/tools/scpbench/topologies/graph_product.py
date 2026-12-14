from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class GraphProductTopology(Topology):
    """A finite Cartesian, lexicographic, or join product of two explicit graphs."""

    product_type: str
    n1: int
    n2: int
    edges1: tuple[tuple[int, int], ...]
    edges2: tuple[tuple[int, int], ...]
    id: str = "graph_product"

    def _parse_vertex(self, vertex: str) -> tuple[int, int]:
        if self.product_type == "join":
            side, separator, index_text = vertex.partition(":")
            if separator != ":" or side not in {"L", "R"} or not index_text.isdigit():
                raise ValueError(f"invalid graph-join vertex: {vertex!r}")
            index = int(index_text)
            side_index = 0 if side == "L" else 1
            limit = self.n1 if side_index == 0 else self.n2
            if not 0 <= index < limit:
                raise ValueError(f"invalid graph-join vertex: {vertex!r}")
            return side_index, index
        parts = vertex.split("|")
        if len(parts) != 2 or not all(part.isdigit() for part in parts):
            raise ValueError(f"invalid graph-product vertex: {vertex!r}")
        left, right = int(parts[0]), int(parts[1])
        if not (0 <= left < self.n1 and 0 <= right < self.n2):
            raise ValueError(f"invalid graph-product vertex: {vertex!r}")
        return left, right

    def validate_vertex_label(self, vertex: str) -> None:
        self._parse_vertex(vertex)

    def vertices(self) -> list[str]:
        if self.product_type == "join":
            return [f"L:{i}" for i in range(self.n1)] + [f"R:{i}" for i in range(self.n2)]
        return [f"{left}|{right}" for left in range(self.n1) for right in range(self.n2)]

    @staticmethod
    def _edge(edges: tuple[tuple[int, int], ...], left: int, right: int) -> bool:
        return (left, right) in edges or (right, left) in edges

    def are_adjacent(self, left: str, right: str) -> bool:
        x1, x2 = self._parse_vertex(left)
        y1, y2 = self._parse_vertex(right)
        if self.product_type == "join":
            if x1 != y1:
                return True
            return self._edge(self.edges1 if x1 == 0 else self.edges2, x2, y2)
        edge1 = self._edge(self.edges1, x1, y1)
        edge2 = self._edge(self.edges2, x2, y2)
        if self.product_type == "cartesian":
            return (x1 == y1 and edge2) or (x2 == y2 and edge1)
        if self.product_type == "lexicographic":
            return edge1 or (x1 == y1 and edge2)
        raise ValueError(f"unknown graph product type: {self.product_type}")
