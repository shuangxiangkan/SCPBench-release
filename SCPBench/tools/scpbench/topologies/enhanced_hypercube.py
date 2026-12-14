from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


@dataclass(frozen=True)
class EnhancedHypercubeTopology(Topology):
    """Enhanced hypercube Q_{n,k}: Q_n plus the suffix-complement matching."""

    n: int
    k: int
    id: str = "enhanced_hypercube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(f"invalid Q_{{{self.n},{self.k}}} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        different = [i for i, pair in enumerate(zip(left, right)) if pair[0] != pair[1]]
        return len(different) == 1 or different == list(range(self.k - 1, self.n))
