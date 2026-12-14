from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings, _bit_complement


@dataclass(frozen=True)
class DivideAndSwapCubeTopology(Topology):
    """Divide-and-swap cube DSC_n (Kim et al.; Definition 1 in Turkmen et
    al. and Definition 3 in Zhou et al., TCS 880). Requires n = 2^d.

    Vertices are bit strings s_1s_2...s_n. Edges: the e(1)-edge flips s_1;
    for each 1 <= k <= d, write u = m1 m2 m3 with |m1| = |m2| = n/2^k; the
    e(2n/2^k)-edge joins u to m2 m1 m3 when m1 != m2 and to
    complement(m1) complement(m2) m3 when m1 = m2."""

    n: int
    id: str = "divide_and_swap_cube"

    def _d(self) -> int:
        return self.n.bit_length() - 1

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"divide_and_swap_cube vertex must be a {self.n}-bit string: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def _neighbors(self, u: str) -> list[str]:
        out = [("1" if u[0] == "0" else "0") + u[1:]]
        for k in range(1, self._d() + 1):
            half = self.n >> k
            m1, m2, m3 = u[:half], u[half:2 * half], u[2 * half:]
            if m1 == m2:
                out.append(_bit_complement(m1) + _bit_complement(m2) + m3)
            else:
                out.append(m2 + m1 + m3)
        return out

    def are_adjacent(self, left: str, right: str) -> bool:
        return right in self._neighbors(left)
