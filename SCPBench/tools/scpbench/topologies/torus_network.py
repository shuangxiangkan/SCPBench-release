from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology, _parse_int_tuple, _tuple_label


@dataclass(frozen=True)
class TorusNetworkTopology(Topology):
    m: int
    n: int
    id: str = "torus_network"

    def _parse_vertex(self, vertex: str) -> tuple[int, int]:
        values = _parse_int_tuple(vertex)
        if len(values) != 2 or not (0 <= values[0] < self.m and 0 <= values[1] < self.n):
            raise ValueError(f"invalid T({self.m},{self.n}) vertex: {vertex!r}")
        return values[0], values[1]

    def validate_vertex_label(self, vertex: str) -> None:
        self._parse_vertex(vertex)

    def vertices(self) -> list[str]:
        return [_tuple_label(v) for v in itertools.product(range(self.m), range(self.n))]

    def are_adjacent(self, left: str, right: str) -> bool:
        x, y = self._parse_vertex(left), self._parse_vertex(right)
        return (x[0] == y[0] and (x[1] - y[1]) % self.n in {1, self.n - 1}) or (
            x[1] == y[1] and (x[0] - y[0]) % self.m in {1, self.m - 1}
        )
