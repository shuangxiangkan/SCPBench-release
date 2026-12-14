from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology


@dataclass(frozen=True)
class TranspositionTreeCayleyGraphTopology(Topology):
    n: int
    tree_edges: tuple[tuple[int, int], ...]
    id: str = "transposition_tree_cayley_graph"

    def __post_init__(self) -> None:
        normalized = tuple(sorted(tuple(sorted(edge)) for edge in self.tree_edges))
        object.__setattr__(self, "tree_edges", normalized)
        self._validate_tree()

    def _validate_tree(self) -> None:
        if len(self.tree_edges) != self.n - 1 or len(set(self.tree_edges)) != len(self.tree_edges):
            raise ValueError("tree_edges must contain exactly n - 1 distinct edges")
        if any(len(edge) != 2 or edge[0] == edge[1] or not (1 <= edge[0] < edge[1] <= self.n) for edge in self.tree_edges):
            raise ValueError("tree_edges must be undirected pairs on vertices 1 through n")

        reached = {1}
        while True:
            expanded = reached | {
                endpoint
                for left, right in self.tree_edges
                if left in reached or right in reached
                for endpoint in (left, right)
            }
            if expanded == reached:
                break
            reached = expanded
        if len(reached) != self.n:
            raise ValueError("tree_edges must form a connected tree")

    def validate_vertex_label(self, vertex: str) -> None:
        if sorted(vertex) != [str(value) for value in range(1, self.n + 1)]:
            raise ValueError(f"invalid Gamma_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        symbols = [str(value) for value in range(1, self.n + 1)]
        return ["".join(values) for values in itertools.permutations(symbols)]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        for first, second in self.tree_edges:
            swapped = list(left)
            swapped[first - 1], swapped[second - 1] = swapped[second - 1], swapped[first - 1]
            if "".join(swapped) == right:
                return True
        return False

    def couple_number(self) -> int:
        """Maximum number of disjoint couples from Definition 4."""

        compatible = {
            index: {
                other
                for other in range(index + 1, len(self.tree_edges))
                if set(self.tree_edges[index]).isdisjoint(self.tree_edges[other])
            }
            for index in range(len(self.tree_edges))
        }

        def maximum(mask: int) -> int:
            if mask == 0:
                return 0
            first_bit = mask & -mask
            first = first_bit.bit_length() - 1
            best = maximum(mask ^ first_bit)
            for other in compatible[first]:
                other_bit = 1 << other
                if mask & other_bit:
                    best = max(best, 1 + maximum(mask ^ first_bit ^ other_bit))
            return best

        return maximum((1 << len(self.tree_edges)) - 1)
