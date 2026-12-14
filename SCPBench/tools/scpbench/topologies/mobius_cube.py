from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings, _bit_complement


@dataclass(frozen=True)
class MobiusCubeTopology(Topology):
    """Mobius cube MQ_n^(0) / MQ_n^(1) (Definitions 1.2 and 1.3 in Zhao et al.).

    Vertices are bit strings u = u_{n-1}...u_1u_0. For 0 <= i <= n-2 the
    i-th neighbor flips bit i when u_{i+1} = 0 and flips bits i..0 when
    u_{i+1} = 1. For i = n-1 the 0-variant flips bit n-1 only and the
    1-variant flips bits n-1..0.
    """

    n: int
    variant: str | None = None
    id: str = "mobius_cube"

    def _variant_bit(self) -> str:
        return "1" if self.variant == "1" else "0"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"mobius_cube vertex must be a {self.n}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _neighbor(self, vertex: str, i: int) -> str:
        # String index 0 holds bit position n-1; position p is index n-1-p.
        upper = vertex[self.n - 1 - i - 1] if i <= self.n - 2 else self._variant_bit()
        idx = self.n - 1 - i
        if upper == "0":
            flipped = "1" if vertex[idx] == "0" else "0"
            return vertex[:idx] + flipped + vertex[idx + 1:]
        return vertex[:idx] + _bit_complement(vertex[idx:])

    def are_adjacent(self, left: str, right: str) -> bool:
        return any(self._neighbor(left, i) == right for i in range(self.n))
