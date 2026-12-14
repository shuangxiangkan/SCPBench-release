from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


def _varietal_cross(suffix: str) -> str:
    """Transversal matching used when the new dimension is a multiple of 3."""
    total_dimension = len(suffix) + 1
    if total_dimension % 3 != 0:
        return suffix
    bits = list(suffix)
    bits[1] = "1" if bits[1] != bits[0] else "0"
    return "".join(bits)


@dataclass(frozen=True)
class VarietalHypercubeTopology(Topology):
    """The recursively defined n-dimensional varietal hypercube VQ_n."""

    n: int
    id: str = "varietal_hypercube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(
                f"varietal_hypercube vertex must be a {self.n}-bit string: {vertex!r}"
            )

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _neighbor(self, vertex: str, position: int) -> str:
        flipped = "1" if vertex[position] == "0" else "0"
        return vertex[:position] + flipped + _varietal_cross(vertex[position + 1 :])

    def are_adjacent(self, left: str, right: str) -> bool:
        return any(self._neighbor(left, position) == right for position in range(self.n))
