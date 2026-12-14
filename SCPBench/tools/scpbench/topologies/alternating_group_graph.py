from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class AlternatingGroupGraphTopology(Topology):
    n: int
    id: str = "alternating_group_graph"

    def validate_vertex_label(self, vertex: str) -> None:
        symbols = [str(value) for value in range(1, self.n + 1)]
        if sorted(vertex) != symbols or not self._is_even(vertex):
            raise ValueError(f"invalid AG_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        symbols = [str(value) for value in range(1, self.n + 1)]
        return [
            "".join(values)
            for values in itertools.permutations(symbols)
            if self._is_even("".join(values))
        ]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        for index in range(2, self.n):
            values = list(left)
            plus = values[:]
            plus[0], plus[1], plus[index] = values[1], values[index], values[0]
            if "".join(plus) == right:
                return True
            minus = values[:]
            minus[0], minus[1], minus[index] = values[index], values[0], values[1]
            if "".join(minus) == right:
                return True
        return False

    def _is_even(self, vertex: str) -> bool:
        inversions = 0
        values = [int(char) for char in vertex]
        for left, right in itertools.combinations(range(len(values)), 2):
            if values[left] > values[right]:
                inversions += 1
        return inversions % 2 == 0
