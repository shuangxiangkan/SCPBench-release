from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


def _pair_map(block: str) -> str:
    # Efe's pair-related map on a 2-bit block x1x0:
    # 00 -> 00, 10 -> 10, 01 -> 11, 11 -> 01 (flip x1 iff x0 = 1).
    x1, x0 = block[0], block[1]
    if x0 == "1":
        x1 = "1" if x1 == "0" else "0"
    return x1 + x0


@dataclass(frozen=True)
class CrossedCubeTopology(Topology):
    """Crossed cube CQ_n (Efe; adjacency as in Pan and Cheng, TCS 824-825).

    Vertices are bit strings u = u_{n-1}...u_1u_0. The d-th neighbor of u
    flips bit d and applies the pair-related map to every aligned 2-bit
    block (2k+1, 2k) lying entirely below bit d.
    """

    n: int
    id: str = "crossed_cube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"crossed_cube vertex must be a {self.n}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _neighbor(self, vertex: str, d: int) -> str:
        # String index 0 holds bit position n-1; position p is index n-1-p.
        bits = list(vertex)
        idx = self.n - 1 - d
        bits[idx] = "1" if bits[idx] == "0" else "0"
        for high in range(1, d, 2):
            hi_idx = self.n - 1 - high
            block = _pair_map(bits[hi_idx] + bits[hi_idx + 1])
            bits[hi_idx], bits[hi_idx + 1] = block[0], block[1]
        return "".join(bits)

    def are_adjacent(self, left: str, right: str) -> bool:
        return any(self._neighbor(left, d) == right for d in range(self.n))
