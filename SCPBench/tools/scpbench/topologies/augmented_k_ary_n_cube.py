from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology, _parse_int_tuple, _tuple_label


@dataclass(frozen=True)
class AugmentedKAryNCubeTopology(Topology):
    """The augmented k-ary n-cube AQ_{n,k}."""

    n: int
    k: int
    id: str = "augmented_k_ary_n_cube"

    def _parse_vertex(self, vertex: str) -> tuple[int, ...]:
        values = _parse_int_tuple(vertex)
        if len(values) != self.n or any(value < 0 or value >= self.k for value in values):
            raise ValueError(f"invalid AQ_{{{self.n},{self.k}}} vertex: {vertex!r}")
        return values

    def validate_vertex_label(self, vertex: str) -> None:
        self._parse_vertex(vertex)

    def vertices(self) -> list[str]:
        return [_tuple_label(tuple(values)) for values in itertools.product(range(self.k), repeat=self.n)]

    def are_adjacent(self, left: str, right: str) -> bool:
        x = self._parse_vertex(left)
        y = self._parse_vertex(right)
        differences = [i for i, pair in enumerate(zip(x, y)) if pair[0] != pair[1]]
        if len(differences) == 1:
            i = differences[0]
            return (x[i] - y[i]) % self.k in {1, self.k - 1}
        for length in range(2, self.n + 1):
            if x[length:] == y[length:]:
                deltas = {(y[i] - x[i]) % self.k for i in range(length)}
                if deltas in ({1}, {self.k - 1}):
                    return True
        return False
