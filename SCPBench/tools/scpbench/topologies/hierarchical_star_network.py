from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology, _parse_int_tuple, _tuple_label


@dataclass(frozen=True)
class HierarchicalStarNetworkTopology(Topology):
    n: int
    id: str = "hierarchical_star_network"

    def _parse_vertex(self, vertex: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
        parts = vertex.split("|")
        if len(parts) != 2:
            raise ValueError(f"invalid HS_{self.n} vertex: {vertex!r}")
        cluster, address = _parse_int_tuple(parts[0]), _parse_int_tuple(parts[1])
        expected = list(range(1, self.n + 1))
        if sorted(cluster) != expected or sorted(address) != expected:
            raise ValueError(f"invalid HS_{self.n} vertex: {vertex!r}")
        return cluster, address

    def validate_vertex_label(self, vertex: str) -> None:
        self._parse_vertex(vertex)

    def vertices(self) -> list[str]:
        permutations = list(itertools.permutations(range(1, self.n + 1)))
        return [f"{_tuple_label(x)}|{_tuple_label(y)}" for x in permutations for y in permutations]

    @staticmethod
    def _swap_first(values: tuple[int, ...], index: int) -> tuple[int, ...]:
        result = list(values)
        result[0], result[index] = result[index], result[0]
        return tuple(result)

    def are_adjacent(self, left: str, right: str) -> bool:
        x, y = self._parse_vertex(left)
        other_x, other_y = self._parse_vertex(right)
        if x == other_x:
            return any(self._swap_first(y, i) == other_y for i in range(1, self.n))
        if x == y:
            swapped = self._swap_first(y, self.n - 1)
            return (other_x, other_y) == (swapped, swapped)
        return (other_x, other_y) == (y, x)
