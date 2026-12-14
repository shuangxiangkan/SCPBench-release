from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class SplitStarNetworkTopology(Topology):
    """Split-star network S^2_n (Cheng et al., as in Zhao and Wang, DAM 341):
    vertices are the permutations of {1..n}; x is adjacent to x(12) (swap of
    positions 1 and 2) and to x*s-_i and x*s+_i for 3 <= i <= n, the two
    3-rotations of the symbols in positions 1, 2, and i."""

    n: int
    id: str = "split_star_network"

    def validate_vertex_label(self, vertex: str) -> None:
        if sorted(vertex) != [str(i) for i in range(1, self.n + 1)]:
            raise ValueError(f"split_star_network vertex must be a permutation of 1..{self.n}: {vertex!r}")

    def vertices(self) -> list[str]:
        return ["".join(p) for p in itertools.permutations([str(i) for i in range(1, self.n + 1)])]

    def are_adjacent(self, left: str, right: str) -> bool:
        swapped = right[1] + right[0] + right[2:]
        if swapped == left:
            return True
        for i in range(2, self.n):  # position i+1 in 1-based notation
            rotated = list(left)
            # left-to-right rotation of positions (1, 2, i): 1 -> 2 -> i -> 1
            rotated[1], rotated[i], rotated[0] = left[0], left[1], left[i]
            if "".join(rotated) == right:
                return True
            rotated = list(left)
            # right-to-left rotation: 1 -> i -> 2 -> 1
            rotated[i], rotated[1], rotated[0] = left[0], left[i], left[1]
            if "".join(rotated) == right:
                return True
        return False
