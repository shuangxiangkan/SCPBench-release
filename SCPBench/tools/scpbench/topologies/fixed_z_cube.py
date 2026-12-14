from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


def _fixed_z_width(dimension: int, k: int) -> int:
    if dimension <= k:
        return 0
    return min(k, dimension - k)


def _fixed_z_cross(suffix: str, k: int) -> str:
    """The permutation phi_k from Definition 4.6 of Zhu's Z-cube paper."""
    width = _fixed_z_width(len(suffix), k)
    if width == 0:
        return suffix
    bits = list(suffix)
    original = tuple(bits)
    for index in range(width):
        bits[index] = "1" if original[index] != original[-width + index] else "0"
    return "".join(bits)


@dataclass(frozen=True)
class FixedZCubeTopology(Topology):
    """The fixed-parameter Z-cube Z_{n,k}."""

    n: int
    k: int
    id: str = "fixed_z_cube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"fixed_z_cube vertex must be a {self.n}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _neighbor(self, vertex: str, position: int) -> str:
        flipped = "1" if vertex[position] == "0" else "0"
        suffix = _fixed_z_cross(vertex[position + 1 :], self.k)
        return vertex[:position] + flipped + suffix

    def are_adjacent(self, left: str, right: str) -> bool:
        return any(self._neighbor(left, position) == right for position in range(self.n))
