from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class NKBubbleSortNetworkTopology(Topology):
    n: int
    k: int
    id: str = "n_k_bubble_sort_network"

    def validate_vertex_label(self, vertex: str) -> None:
        expected = [str(value) for value in range(1, self.n + 1)]
        if len(vertex) != self.k or len(set(vertex)) != self.k or any(symbol not in expected for symbol in vertex):
            raise ValueError(f"invalid B_({self.n},{self.k}) vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        symbols = [str(value) for value in range(1, self.n + 1)]
        return ["".join(values) for values in itertools.permutations(symbols, self.k)]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)

        if left[1:] == right[1:] and right[0] not in left:
            return True
        for index in range(self.k - 1):
            swapped = list(left)
            swapped[index], swapped[index + 1] = swapped[index + 1], swapped[index]
            if "".join(swapped) == right:
                return True
        return False
