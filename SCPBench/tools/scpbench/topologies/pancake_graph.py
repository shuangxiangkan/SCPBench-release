from __future__ import annotations

from dataclasses import dataclass

from .star_graph import StarGraphTopology


@dataclass(frozen=True)
class PancakeGraphTopology(StarGraphTopology):
    id: str = "pancake_graph"

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        return any(left[:size][::-1] + left[size:] == right for size in range(2, self.n + 1))
