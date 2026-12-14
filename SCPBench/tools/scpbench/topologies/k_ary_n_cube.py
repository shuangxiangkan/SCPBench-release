from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology, _parse_int_tuple, _tuple_label


@dataclass(frozen=True)
class KAryNCubeTopology(Topology):
    n: int
    k: int
    id: str = "k_ary_n_cube"

    def validate_vertex_label(self, vertex: str) -> None:
        values = _parse_int_tuple(vertex)
        if len(values) != self.n or any(value < 0 or value >= self.k for value in values):
            raise ValueError(f"invalid Q_{self.n}^{self.k} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return [
            _tuple_label(tuple(values))
            for values in itertools.product(range(self.k), repeat=self.n)
        ]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        left_values = _parse_int_tuple(left)
        right_values = _parse_int_tuple(right)
        diffs = [
            (a, b)
            for a, b in zip(left_values, right_values)
            if a != b
        ]
        if len(diffs) != 1:
            return False
        a, b = diffs[0]
        return (a - b) % self.k == 1 or (b - a) % self.k == 1
