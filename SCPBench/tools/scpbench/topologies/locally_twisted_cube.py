from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


@dataclass(frozen=True)
class LocallyTwistedCubeTopology(Topology):
    """Locally twisted cube LTQ_n (non-recursive definition of Yang et al.,
    as restated in Definition 3.2 of Ba, IJCM:CST 2025).

    Vertices are bit strings x = x_1x_2...x_n (string index k-1 holds x_k).
    The k-dimensional neighbor of x flips x_k and, for 1 <= k <= n-2, adds
    x_n to x_{k+1} (mod 2); for k in {n-1, n} it flips x_k only.
    """

    n: int
    id: str = "locally_twisted_cube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"locally_twisted_cube vertex must be a {self.n}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _neighbor(self, vertex: str, k: int) -> str:
        bits = list(vertex)
        bits[k - 1] = "1" if bits[k - 1] == "0" else "0"
        if k <= self.n - 2 and vertex[self.n - 1] == "1":
            bits[k] = "1" if bits[k] == "0" else "0"
        return "".join(bits)

    def are_adjacent(self, left: str, right: str) -> bool:
        return any(self._neighbor(left, k) == right for k in range(1, self.n + 1))
