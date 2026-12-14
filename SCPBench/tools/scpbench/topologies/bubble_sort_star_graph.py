from __future__ import annotations

from dataclasses import dataclass

from .star_graph import StarGraphTopology


@dataclass(frozen=True)
class BubbleSortStarGraphTopology(StarGraphTopology):
    id: str = "bubble_sort_star_graph"

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        if super().are_adjacent(left, right):
            return True
        for index in range(self.n - 1):
            swapped = list(left)
            swapped[index], swapped[index + 1] = swapped[index + 1], swapped[index]
            if "".join(swapped) == right:
                return True
        return False
