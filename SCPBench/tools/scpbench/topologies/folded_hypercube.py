from __future__ import annotations

from dataclasses import dataclass

from ..topology import _bit_complement
from .hypercube import HypercubeTopology


@dataclass(frozen=True)
class FoldedHypercubeTopology(HypercubeTopology):
    id: str = "folded_hypercube"

    def are_adjacent(self, left: str, right: str) -> bool:
        return super().are_adjacent(left, right) or right == _bit_complement(left)
