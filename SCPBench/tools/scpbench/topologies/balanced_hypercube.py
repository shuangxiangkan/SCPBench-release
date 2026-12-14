from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology, _parse_int_tuple, _tuple_label


@dataclass(frozen=True)
class BalancedHypercubeTopology(Topology):
    n: int
    id: str = "balanced_hypercube"

    def validate_vertex_label(self, vertex: str) -> None:
        values = _parse_int_tuple(vertex)
        if len(values) != self.n or any(value < 0 or value > 3 for value in values):
            raise ValueError(f"invalid BH_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return [
            _tuple_label(tuple(values))
            for values in itertools.product(range(4), repeat=self.n)
        ]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        left_values = _parse_int_tuple(left)
        right_values = _parse_int_tuple(right)
        return self._one_way_adjacent(left_values, right_values) or self._one_way_adjacent(right_values, left_values)

    def _one_way_adjacent(self, left_values: tuple[int, ...], right_values: tuple[int, ...]) -> bool:
        diffs = [index for index, (a, b) in enumerate(zip(left_values, right_values)) if a != b]
        if not diffs:
            return False
        if diffs == [0]:
            return (left_values[0] - right_values[0]) % 4 in {1, 3}
        if len(diffs) == 2 and 0 in diffs:
            dim = diffs[1]
            if (left_values[0] - right_values[0]) % 4 not in {1, 3}:
                return False
            direction = 1 if left_values[0] % 2 == 0 else -1
            return (right_values[dim] - left_values[dim]) % 4 == direction % 4
        return False
