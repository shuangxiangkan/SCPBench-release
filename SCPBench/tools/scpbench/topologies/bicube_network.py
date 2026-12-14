from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings, _bit_complement


@dataclass(frozen=True)
class BicubeNetworkTopology(Topology):
    n: int
    id: str = "bicube_network"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"invalid BQ_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    @staticmethod
    def _even(bits: str) -> bool:
        return bits.count("1") % 2 == 0

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        if left[0] == right[0]:
            return sum(a != b for a, b in zip(left[1:], right[1:])) == 1
        if self.n == 2:
            return left[1] == right[1]
        if self.n % 2:
            x, y = left[1:], right[1:]
        else:
            if left[1] != right[1]:
                return False
            x, y = left[2:], right[2:]
        return (self._even(x) and self._even(y) and x == y) or (
            not self._even(x) and not self._even(y) and x == _bit_complement(y)
        )
