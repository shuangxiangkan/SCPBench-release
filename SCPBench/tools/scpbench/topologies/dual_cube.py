from __future__ import annotations

from dataclasses import dataclass

from ..graph import Graph
from ..topology import Topology
from .exchanged_hypercube import ExchangedHypercubeTopology


@dataclass(frozen=True)
class DualCubeTopology(Topology):
    """Dual cube D_n (Li and Peng), represented through D_n = EH(n-1, n-1).

    D_n has the (2n-1)-bit strings as vertices. Two vertices are adjacent
    when they differ in exactly one position i, where i = 2n-1, or
    i <= n-1 and the last bit is 0, or n <= i <= 2n-2 and the last bit
    is 1. This is the adjacency rule of the exchanged hypercube with
    s = t = n-1.
    """

    n: int
    id: str = "dual_cube"

    def _equivalent(self) -> ExchangedHypercubeTopology:
        return ExchangedHypercubeTopology(s=self.n - 1, t=self.n - 1)

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != 2 * self.n - 1 or any(bit not in "01" for bit in vertex):
            raise ValueError(f"dual_cube vertex must be a {2 * self.n - 1}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return self._equivalent().vertices()

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        return self._equivalent().are_adjacent(left, right)

    def build_graph(self) -> Graph:
        return self._equivalent().build_graph()
