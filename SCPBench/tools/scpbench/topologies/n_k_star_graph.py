from __future__ import annotations

from dataclasses import dataclass

from .arrangement_graph import ArrangementGraphTopology


@dataclass(frozen=True)
class NKStarGraphTopology(ArrangementGraphTopology):
    id: str = "n_k_star_graph"

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        for index in range(1, self.k):
            swapped = list(left)
            swapped[0], swapped[index] = swapped[index], swapped[0]
            if "".join(swapped) == right:
                return True
        if left[1:] == right[1:] and left[0] != right[0]:
            return right[0] not in left[1:] and left[0] not in right[1:]
        return False
