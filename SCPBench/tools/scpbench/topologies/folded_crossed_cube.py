from __future__ import annotations

from dataclasses import dataclass

from .crossed_cube import CrossedCubeTopology


@dataclass(frozen=True)
class FoldedCrossedCubeTopology(CrossedCubeTopology):
    """Folded crossed cube FCQ_n.

    FCQ_n augments CQ_n with the perfect matching that joins every binary
    string to its bitwise complement.
    """

    id: str = "folded_crossed_cube"

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        complementary = all(a != b for a, b in zip(left, right))
        return complementary or super().are_adjacent(left, right)
