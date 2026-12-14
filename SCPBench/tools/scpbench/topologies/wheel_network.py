from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class WheelTopology(Topology):
    """Wheel network CW_n (Shi et al.), as defined in Feng and Wang,
    'Structure connectivity and substructure connectivity of wheel networks'.

    CW_n is the Cayley graph on the n! permutations u = u_1...u_n with
    generating set

        S = {(1 i) : 2 <= i <= n} u {(i i+1) : 2 <= i <= n-1} u {(2 n)},

    i.e. u ~ v iff v is obtained from u by swapping the symbols in two
    positions given by one of those transpositions. CW_n is (2n-2)-regular,
    bipartite, vertex-transitive, and has no triangles.

    NOTE: this is not the elementary "wheel graph" (a hub joined to a cycle).
    """

    n: int
    id: str = "wheel_network"

    def _generators(self) -> list[tuple[int, int]]:
        gens = [(1, i) for i in range(2, self.n + 1)]
        gens += [(i, i + 1) for i in range(2, self.n)]
        gens.append((2, self.n))
        return gens

    def validate_vertex_label(self, vertex: str) -> None:
        if sorted(vertex) != [str(i) for i in range(1, self.n + 1)]:
            raise ValueError(f"wheel_network vertex must be a permutation of 1..{self.n}: {vertex!r}")

    def vertices(self) -> list[str]:
        return ["".join(p) for p in itertools.permutations([str(i) for i in range(1, self.n + 1)])]

    def are_adjacent(self, left: str, right: str) -> bool:
        for i, j in self._generators():
            swapped = list(left)
            swapped[i - 1], swapped[j - 1] = swapped[j - 1], swapped[i - 1]
            if "".join(swapped) == right:
                return True
        return False
