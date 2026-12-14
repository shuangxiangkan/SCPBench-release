from __future__ import annotations

from dataclasses import dataclass

from ..topology import _bit_complement
from .locally_twisted_cube import LocallyTwistedCubeTopology


@dataclass(frozen=True)
class FoldedLocallyTwistedCubeTopology(LocallyTwistedCubeTopology):
    """Folded locally twisted cube FLTQ_n (Definition 3.3 of Ba, IJCM:CST
    2025): LTQ_n plus the complement edge u ~ u^c at every vertex."""

    id: str = "folded_locally_twisted_cube"

    def are_adjacent(self, left: str, right: str) -> bool:
        return super().are_adjacent(left, right) or right == _bit_complement(left)
