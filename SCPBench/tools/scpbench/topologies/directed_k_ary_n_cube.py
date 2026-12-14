from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class DirectedKAryNCubeTopology(Topology):
    """Directed k-ary n-cube D_n^k (Wang and Meng, IJPEDS 37): vertices
    are x_{n-1}...x_0 over Z_k with an arc from x to y iff y increases
    exactly one coordinate by 1 (mod k)."""

    n: int
    k: int
    id: str = "directed_k_ary_n_cube"
    directed = True

    def validate_vertex_label(self, vertex: str) -> None:
        digits = [str(i) for i in range(self.k)]
        if len(vertex) != self.n or any(c not in digits for c in vertex):
            raise ValueError(
                f"directed_k_ary_n_cube vertex must be a {self.n}-digit string over 0..{self.k - 1}: {vertex!r}"
            )

    def vertices(self) -> list[str]:
        return ["".join(p) for p in itertools.product([str(i) for i in range(self.k)], repeat=self.n)]

    def are_adjacent(self, left: str, right: str) -> bool:
        diff = [i for i in range(self.n) if left[i] != right[i]]
        if len(diff) != 1:
            return False
        i = diff[0]
        return int(right[i]) == (int(left[i]) + 1) % self.k
