from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings, _bit_complement


@dataclass(frozen=True)
class AugmentedCubeTopology(Topology):
    n: int
    id: str = "augmented_cube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"invalid AQ_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        return self._adjacent(left, right)

    def _adjacent(self, left: str, right: str) -> bool:
        if len(left) == 1:
            return left != right
        if left[0] == right[0]:
            return self._adjacent(left[1:], right[1:])
        suffix = left[1:]
        other = right[1:]
        complement = _bit_complement(other)
        return suffix == other or suffix == complement
