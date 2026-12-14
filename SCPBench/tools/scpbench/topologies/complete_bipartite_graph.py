from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class CompleteBipartiteGraphTopology(Topology):
    n1: int
    n2: int
    id: str = "complete_bipartite_graph"

    def _parse_vertex(self, vertex: str) -> tuple[str, int]:
        side, separator, index_text = vertex.partition(":")
        if separator != ":" or side not in {"L", "R"} or not index_text.isdigit():
            raise ValueError(f"invalid K_{{{self.n1},{self.n2}}} vertex: {vertex!r}")
        index = int(index_text)
        limit = self.n1 if side == "L" else self.n2
        if not 0 <= index < limit:
            raise ValueError(f"invalid K_{{{self.n1},{self.n2}}} vertex: {vertex!r}")
        return side, index

    def validate_vertex_label(self, vertex: str) -> None:
        self._parse_vertex(vertex)

    def vertices(self) -> list[str]:
        return [f"L:{i}" for i in range(self.n1)] + [f"R:{i}" for i in range(self.n2)]

    def are_adjacent(self, left: str, right: str) -> bool:
        return self._parse_vertex(left)[0] != self._parse_vertex(right)[0]
