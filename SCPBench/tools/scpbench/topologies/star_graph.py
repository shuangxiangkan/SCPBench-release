from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class StarGraphTopology(Topology):
    n: int
    id: str = "star_graph"

    def validate_vertex_label(self, vertex: str) -> None:
        if sorted(vertex) != [str(value) for value in range(1, self.n + 1)]:
            raise ValueError(f"invalid S_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return ["".join(values) for values in itertools.permutations([str(i) for i in range(1, self.n + 1)])]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        for index in range(1, self.n):
            swapped = list(left)
            swapped[0], swapped[index] = swapped[index], swapped[0]
            if "".join(swapped) == right:
                return True
        return False
