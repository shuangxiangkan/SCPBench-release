from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings, _bit_complement


@dataclass(frozen=True)
class HalfHypercubeTopology(Topology):
    n: int
    id: str = "half_hypercube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"invalid HH_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        split = self.n // 2
        left_cluster, right_cluster = left[:split], right[:split]

        if left_cluster == right_cluster:
            return sum(a != b for a, b in zip(left[split:], right[split:])) == 1
        return self._external_neighbor(left) == right

    def _external_neighbor(self, vertex: str) -> str:
        split = self.n // 2
        cluster = vertex[:split]
        position = vertex[split:]
        reduced_position = position if self.n % 2 == 0 else position[:-1]

        if cluster == reduced_position:
            return _bit_complement(vertex)
        if self.n % 2 == 0:
            return reduced_position + cluster
        return reduced_position + cluster + _bit_complement(position[-1])
