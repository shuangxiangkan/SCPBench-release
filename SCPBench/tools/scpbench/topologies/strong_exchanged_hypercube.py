from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


@dataclass(frozen=True)
class StrongExchangedHypercubeTopology(Topology):
    """Strong exchanged hypercube SEH(s, t) (Ma and Ren, TCS 1069).

    Vertices are (s + t + 1)-bit strings a_{s-1}...a_0 b_{t-1}...b_0 c.
    Edges: E1 flips c; E2 flips one a_i when c = 0; E3 flips one b_j when
    c = 1; E4 flips a_0 when c = 1. SEH(s, t) = EH(s, t) plus E4.
    """

    s: int
    t: int
    id: str = "strong_exchanged_hypercube"

    def _length(self) -> int:
        return self.s + self.t + 1

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self._length() or any(bit not in "01" for bit in vertex):
            raise ValueError(
                f"strong_exchanged_hypercube vertex must be a {self._length()}-bit string: {vertex!r}"
            )

    def vertices(self) -> list[str]:
        return _binary_strings(self._length())

    def are_adjacent(self, left: str, right: str) -> bool:
        diff = [i for i in range(self._length()) if left[i] != right[i]]
        if len(diff) != 1:
            return False
        pos = diff[0]
        c = left[-1]
        if pos == self._length() - 1:
            return True  # E1: flip c
        if pos < self.s:
            # a-block position: index i counts a_{s-1} at string index 0,
            # so a_0 sits at string index s - 1.
            if c == "0":
                return True  # E2
            return pos == self.s - 1  # E4 flips a_0 when c = 1
        return c == "1"  # E3: flip one b_j when c = 1

