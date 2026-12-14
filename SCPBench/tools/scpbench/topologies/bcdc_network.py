from __future__ import annotations

from dataclasses import dataclass

from ..graph import Graph
from ..topology import Topology
from .crossed_cube import CrossedCubeTopology


@dataclass(frozen=True)
class BCDCNetworkTopology(Topology):
    """BCDC network B_n (Wang et al.), as characterised in Ba and Zhang
    (arXiv:2212.13003, Lemma 4.2(iii)): B_n is the **line graph of the
    crossed cube CQ_n**.

    Vertices are the edges of CQ_n, written "a|b" with a < b; two are
    adjacent iff the underlying edges share an endpoint. B_n is
    (2n-2)-regular with n * 2^(n-1) vertices.
    """

    n: int
    id: str = "bcdc_network"

    def _base(self) -> Graph:
        return CrossedCubeTopology(n=self.n).build_graph()

    def _edges(self) -> list[str]:
        base = self._base()
        seen = set()
        for u in sorted(base.vertices):
            for v in base.neighbors(u):
                seen.add(tuple(sorted((u, v))))
        return ["|".join(pair) for pair in sorted(seen)]

    def validate_vertex_label(self, vertex: str) -> None:
        if vertex not in set(self._edges()):
            raise ValueError(f"bcdc_network vertex must be an edge of CQ_{self.n}: {vertex!r}")

    def vertices(self) -> list[str]:
        return self._edges()

    def are_adjacent(self, left: str, right: str) -> bool:
        a = set(left.split("|"))
        b = set(right.split("|"))
        return len(a & b) == 1
