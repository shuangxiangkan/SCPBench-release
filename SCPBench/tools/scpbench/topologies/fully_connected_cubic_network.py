from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class FullyConnectedCubicNetworkTopology(Topology):
    """Fully connected cubic network FC_n (Definition 8 in the Mathematics
    2025 paper, after [21]).

    Vertices are n-digit strings over Z8. FC_1 = Q_3 (two digits adjacent
    iff their 3-bit forms differ in one bit). FC_n joins eight copies of
    FC_{n-1} by the intercubic edges (s t^{n-1}, t s^{n-1}) for s != t.
    """

    n: int
    id: str = "fully_connected_cubic_network"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(c not in "01234567" for c in vertex):
            raise ValueError(
                f"fully_connected_cubic_network vertex must be a {self.n}-digit string over 0..7: {vertex!r}"
            )

    def vertices(self) -> list[str]:
        return ["".join(p) for p in itertools.product("01234567", repeat=self.n)]

    def are_adjacent(self, left: str, right: str) -> bool:
        # Within a common prefix, the last differing level acts like FC_1.
        if left[:-1] == right[:-1] and left[-1] != right[-1]:
            x, y = int(left[-1]), int(right[-1])
            return bin(x ^ y).count("1") == 1
        if left[:-1] == right[:-1]:
            return False
        # Recursive copies share proper prefixes; check intercubic edges at
        # the outermost level where the prefixes diverge.
        for level in range(self.n - 1):
            if left[:level] != right[:level]:
                return False
            s, t = left[level], right[level]
            if s != t:
                width = self.n - level - 1
                return left[level + 1:] == t * width and right[level + 1:] == s * width
        return False

