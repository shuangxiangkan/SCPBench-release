from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class ArrangementGraphTopology(Topology):
    n: int
    k: int
    id: str = "arrangement_graph"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.k:
            raise ValueError(f"invalid A_{{{self.n},{self.k}}} vertex: {vertex!r}")
        symbols = [str(value) for value in range(1, self.n + 1)]
        if any(char not in symbols for char in vertex) or len(set(vertex)) != self.k:
            raise ValueError(f"invalid A_{{{self.n},{self.k}}} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        symbols = [str(value) for value in range(1, self.n + 1)]
        return ["".join(values) for values in itertools.permutations(symbols, self.k)]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        return sum(a != b for a, b in zip(left, right)) == 1
