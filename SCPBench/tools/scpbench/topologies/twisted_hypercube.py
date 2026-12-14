from __future__ import annotations

import math
from dataclasses import dataclass

from ..topology import Topology, _binary_strings


def _kappa(m: int) -> int:
    # Definition 2.1 of Zhu's twisted hypercubes: kappa(1) = 0 and
    # kappa(m) = max{1, ceil(log2 m - 2 log2 log2 m)} for m >= 2.
    if m <= 1:
        return 0
    value = math.log2(m) - 2 * math.log2(math.log2(m)) if m > 2 else 1.0
    if m == 2:
        value = 1.0
    return max(1, math.ceil(value - 1e-12))


def _phi(suffix: str) -> str:
    # Definition 2.2: XOR the first kappa(m) bits with the last kappa(m)
    # bits and keep the rest, where m = len(suffix).
    m = len(suffix)
    k = _kappa(m)
    if k == 0:
        return suffix
    head = "".join(
        "1" if suffix[i] != suffix[m - k + i] else "0" for i in range(k)
    )
    return head + suffix[k:]


@dataclass(frozen=True)
class TwistedHypercubeTopology(Topology):
    """Twisted hypercube H_n (Definition 2.3 of the arXiv:1803.08408 paper):
    H_1 = K_2 and H_n joins 0x to 1*phi(x) between two copies of H_{n-1}.

    Vertices are bit strings u = u_1u_2...u_n. The i-th neighbor of u keeps
    u_1...u_{i-1}, flips u_i, and applies phi to the suffix u_{i+1}...u_n.
    """

    n: int
    id: str = "twisted_hypercube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"twisted_hypercube vertex must be a {self.n}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _neighbor(self, vertex: str, i: int) -> str:
        flipped = "1" if vertex[i - 1] == "0" else "0"
        return vertex[: i - 1] + flipped + _phi(vertex[i:])

    def are_adjacent(self, left: str, right: str) -> bool:
        return any(self._neighbor(left, i) == right for i in range(1, self.n + 1))
