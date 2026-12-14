from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology, _bit_complement


@dataclass(frozen=True)
class HierarchicalFoldedCubeTopology(Topology):
    n: int
    id: str = "hierarchical_folded_cube"

    def validate_vertex_label(self, vertex: str) -> None:
        parts = vertex.split("|")
        if (
            len(parts) != 2
            or any(len(part) != self.n for part in parts)
            or any(bit not in "01" for part in parts for bit in part)
        ):
            raise ValueError(f"invalid HFQ_{self.n} vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        strings = ["".join(bits) for bits in itertools.product("01", repeat=self.n)]
        return [f"{cluster}|{address}" for cluster in strings for address in strings]

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        alpha, address = left.split("|")
        beta, other_address = right.split("|")

        if alpha == beta:
            return (
                sum(a != b for a, b in zip(address, other_address)) == 1
                or address == _bit_complement(other_address)
            )
        if alpha == address:
            return beta == other_address == _bit_complement(alpha)
        return beta == address and other_address == alpha
