from __future__ import annotations

from dataclasses import dataclass

from .half_hypercube import HalfHypercubeTopology


@dataclass(frozen=True)
class HierarchicalCubicNetworkTopology(HalfHypercubeTopology):
    """HCN_n represented through the isomorphism HCN_n ~= HH_(2n)."""

    id: str = "hierarchical_cubic_network"

    @property
    def half_hypercube_dimension(self) -> int:
        return 2 * self.n

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.half_hypercube_dimension or any(bit not in "01" for bit in vertex):
            raise ValueError(f"invalid HCN_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        from ..topology import _binary_strings

        return _binary_strings(self.half_hypercube_dimension)

    def are_adjacent(self, left: str, right: str) -> bool:
        equivalent = HalfHypercubeTopology(self.half_hypercube_dimension)
        return equivalent.are_adjacent(left, right)
