from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class BurntPancakeGraphTopology(Topology):
    n: int
    id: str = "burnt_pancake_graph"

    def validate_vertex_label(self, vertex: str) -> None:
        parts = vertex.split(",")
        if len(parts) != self.n:
            raise ValueError(f"invalid BP_{self.n} vertex: {vertex!r}")
        seen = set()
        for part in parts:
            if len(part) < 2 or part[0] not in "+-":
                raise ValueError(f"invalid BP_{self.n} vertex: {vertex!r}")
            value = int(part[1:])
            if value < 1 or value > self.n or value in seen:
                raise ValueError(f"invalid BP_{self.n} vertex: {vertex!r}")
            seen.add(value)

    def vertices(self) -> list[str]:
        labels = [str(value) for value in range(1, self.n + 1)]
        vertices = []
        for permutation in itertools.permutations(labels):
            for signs in itertools.product("+-", repeat=self.n):
                vertices.append(",".join(sign + value for sign, value in zip(signs, permutation)))
        return vertices

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        parts = left.split(",")
        return any(",".join(self._flip_prefix(parts, size)) == right for size in range(1, self.n + 1))

    def _flip_prefix(self, parts: list[str], size: int) -> list[str]:
        prefix = [
            ("+" if part[0] == "-" else "-") + part[1:]
            for part in reversed(parts[:size])
        ]
        return prefix + parts[size:]
