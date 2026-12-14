from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


def _spined_cross(suffix: str) -> str:
    """Matching map in the recursive definition of SQ_n."""
    total_dimension = len(suffix) + 1
    bits = list(suffix)
    if total_dimension in {3, 4}:
        bits[0] = "1" if bits[0] != bits[-1] else "0"
    elif total_dimension >= 5:
        first = "1" if bits[0] != bits[-2] else "0"
        second = "1" if bits[1] != bits[-1] else "0"
        bits[0], bits[1] = first, second
    return "".join(bits)


@dataclass(frozen=True)
class SpinedCubeTopology(Topology):
    """The recursively defined n-dimensional spined cube SQ_n."""

    n: int
    id: str = "spined_cube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"spined_cube vertex must be a {self.n}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _neighbor(self, vertex: str, position: int) -> str:
        flipped = "1" if vertex[position] == "0" else "0"
        return vertex[:position] + flipped + _spined_cross(vertex[position + 1 :])

    def are_adjacent(self, left: str, right: str) -> bool:
        return any(self._neighbor(left, position) == right for position in range(self.n))
