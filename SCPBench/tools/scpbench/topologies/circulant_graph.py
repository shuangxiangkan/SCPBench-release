from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class CirculantGraphTopology(Topology):
    n: int
    jumps: tuple[int, ...] = (1,)
    id: str = "circulant_graph"

    def validate_vertex_label(self, vertex: str) -> None:
        value = int(vertex)
        if value < 0 or value >= self.n:
            raise ValueError(f"invalid circulant vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return [str(value) for value in range(self.n)]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        diff = (int(left) - int(right)) % self.n
        return diff in self.jumps or (-diff) % self.n in self.jumps
