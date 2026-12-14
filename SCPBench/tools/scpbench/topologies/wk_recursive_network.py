from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class WKRecursiveNetworkTopology(Topology):
    """WK-recursive network K(d, t) (Definition 1 in You et al., TCS 910):
    vertices are t-digit strings over {0..d-1}. Vertex c_{t-1}...c_1c_0 is
    adjacent to (1) c_{t-1}...c_1b for b != c_0 (substituting edges) and
    (2) for the maximal trailing block c_{j-1} = ... = c_0 with c_j != c_{j-1},
    the j-flipping edge joins prefix + c_j + (c_{j-1})^j to
    prefix + c_{j-1} + (c_j)^j."""

    d: int
    t: int
    id: str = "wk_recursive_network"

    def validate_vertex_label(self, vertex: str) -> None:
        digits = [str(i) for i in range(self.d)]
        if len(vertex) != self.t or any(c not in digits for c in vertex):
            raise ValueError(f"wk_recursive_network vertex must be a {self.t}-digit string over 0..{self.d-1}: {vertex!r}")

    def vertices(self) -> list[str]:
        return ["".join(p) for p in itertools.product([str(i) for i in range(self.d)], repeat=self.t)]

    def are_adjacent(self, left: str, right: str) -> bool:
        if left[:-1] == right[:-1] and left[-1] != right[-1]:
            return True
        # trailing block of left: left = P + a + b^j with a != b
        j = 1
        while j < self.t and left[-j - 1] == left[-1]:
            j += 1
        if j >= self.t:
            return False  # open vertex: all digits equal, no flipping edge
        a = left[self.t - j - 1]
        b = left[-1]
        if a == b:
            return False
        flipped = left[: self.t - j - 1] + b + a * j
        return right == flipped
