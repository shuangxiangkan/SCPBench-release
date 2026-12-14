from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


@dataclass(frozen=True)
class ExchangedHypercubeTopology(Topology):
    """Exchanged hypercube EH(s,t)."""

    s: int
    t: int
    id: str = "exchanged_hypercube"

    def _length(self) -> int:
        return self.s + self.t + 1

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self._length() or any(bit not in "01" for bit in vertex):
            raise ValueError(
                f"exchanged_hypercube vertex must be a {self._length()}-bit string: {vertex!r}"
            )

    def vertices(self) -> list[str]:
        return _binary_strings(self._length())

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        differing = [index for index in range(self._length()) if left[index] != right[index]]
        if len(differing) != 1:
            return False
        position = differing[0]
        if position == self._length() - 1:
            return True
        if left[-1] == "0":
            return position < self.s
        return self.s <= position < self.s + self.t
