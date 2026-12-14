from __future__ import annotations

import itertools
import random
from dataclasses import dataclass, field

from ..graph import Graph
from ..topology import Topology, _binary_strings


@dataclass(frozen=True)
class HypercubeLikeNetworkTopology(Topology):
    """Hypercube-like network HL_n (Lin, Cheng, Liptak, PPL 30).

    HL_n is a *family*: HL_1 = {K_2} and G0 (+)_M G1 in HL_n for any
    G0, G1 in HL_{n-1} and any perfect matching M between them. Theorems
    about HL_n hold for every member, so finite validation samples
    members. This generator builds one reproducible member: `seed = 0`
    uses identity matchings at every level (giving the hypercube Q_n);
    any other seed draws pseudorandom matchings at every level.

    The optional `matching` parameter (kept for compatibility) is a tuple
    of (left, right) label pairs overriding the top-level matching.
    """

    n: int
    matching: tuple[tuple[str, str], ...] = ()
    seed: int = 0
    id: str = "hypercube_like_network"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"hypercube_like_network vertex must be a {self.n}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _edges(self, level: int, rng: random.Random) -> set[tuple[str, str]]:
        # Returns edges among bit strings of length `level`.
        if level == 1:
            return {("0", "1")}
        left = self._edges(level - 1, rng)
        right = self._edges(level - 1, rng)
        edges = {("0" + a, "0" + b) for a, b in left} | {("1" + a, "1" + b) for a, b in right}
        labels = _binary_strings(level - 1)
        partners = list(labels)
        if self.seed != 0:
            rng.shuffle(partners)
        edges |= {("0" + a, "1" + b) for a, b in zip(labels, partners)}
        return edges

    def build_graph(self) -> Graph:
        rng = random.Random(self.seed)
        edges = self._edges(self.n, rng)
        if self.matching:
            edges = {(a, b) for a, b in edges if a[0] == b[0]}
            edges |= {tuple(pair) for pair in self.matching}
        vertices = frozenset(self.vertices())
        adjacency = {v: set() for v in vertices}
        for a, b in edges:
            adjacency[a].add(b)
            adjacency[b].add(a)
        return Graph(vertices, {v: frozenset(s) for v, s in adjacency.items()})

    def are_adjacent(self, left: str, right: str) -> bool:
        graph = self.build_graph()
        return right in graph.neighbors(left)
