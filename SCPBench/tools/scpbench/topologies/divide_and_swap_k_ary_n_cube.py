from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology, _parse_int_tuple, _tuple_label


@dataclass(frozen=True)
class DivideAndSwapKAryNCubeTopology(Topology):
    n: int
    k: int
    id: str = "divide_and_swap_k_ary_n_cube"

    def _d(self) -> int:
        return self.n.bit_length() - 1

    def _values(self, vertex: str) -> tuple[int, ...]:
        try:
            values = _parse_int_tuple(vertex)
        except ValueError as exc:
            raise ValueError(f"invalid DSC_{self.n}^{self.k} vertex: {vertex!r}") from exc
        if len(values) != self.n or any(value < 0 or value >= self.k for value in values):
            raise ValueError(f"invalid DSC_{self.n}^{self.k} vertex: {vertex!r}")
        return values

    def validate_vertex_label(self, vertex: str) -> None:
        self._values(vertex)

    def vertices(self) -> list[str]:
        return [_tuple_label(values) for values in itertools.product(range(self.k), repeat=self.n)]

    def _neighbors(self, vertex: str) -> set[str]:
        values = self._values(vertex)
        neighbors = {
            _tuple_label(((values[0] - 1) % self.k,) + values[1:]),
            _tuple_label(((values[0] + 1) % self.k,) + values[1:]),
        }
        for level in range(1, self._d() + 1):
            block_size = self.n >> level
            first = values[:block_size]
            second = values[block_size : 2 * block_size]
            rest = values[2 * block_size :]
            if first == second:
                complement = lambda block: tuple(self.k - 1 - value for value in block)
                adjacent = complement(first) + complement(second) + rest
            else:
                adjacent = second + first + rest
            neighbors.add(_tuple_label(adjacent))
        return neighbors

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(right)
        return right in self._neighbors(left)
