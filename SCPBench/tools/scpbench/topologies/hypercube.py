from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


@dataclass(frozen=True)
class HypercubeTopology(Topology):
    n: int
    id: str = "hypercube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"invalid Q_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        return sum(a != b for a, b in zip(left, right)) == 1
