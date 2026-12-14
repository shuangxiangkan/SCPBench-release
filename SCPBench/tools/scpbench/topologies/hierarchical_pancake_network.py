from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..topology import Topology, _parse_int_tuple, _tuple_label


@dataclass(frozen=True)
class HierarchicalPancakeNetworkTopology(Topology):
    """Hierarchical pancake network HPG_n from Guo et al."""

    n: int
    id: str = "hierarchical_pancake_network"

    def _parse_vertex(self, vertex: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
        parts = vertex.split("|")
        if len(parts) != 2:
            raise ValueError(f"invalid HPG_{self.n} vertex: {vertex!r}")
        try:
            cluster = _parse_int_tuple(parts[0])
            address = _parse_int_tuple(parts[1])
        except ValueError as error:
            raise ValueError(f"invalid HPG_{self.n} vertex: {vertex!r}") from error
        expected = list(range(1, self.n + 1))
        if sorted(cluster) != expected or sorted(address) != expected:
            raise ValueError(f"invalid HPG_{self.n} vertex: {vertex!r}")
        return cluster, address

    def validate_vertex_label(self, vertex: str) -> None:
        self._parse_vertex(vertex)

    def vertices(self) -> list[str]:
        permutations = list(itertools.permutations(range(1, self.n + 1)))
        return [
            f"{_tuple_label(cluster)}|{_tuple_label(address)}"
            for cluster in permutations
            for address in permutations
        ]

    @staticmethod
    def _external_neighbor(
        cluster: tuple[int, ...], address: tuple[int, ...]
    ) -> tuple[tuple[int, ...], tuple[int, ...]]:
        if cluster == address:
            reversed_address = address[::-1]
            return reversed_address, reversed_address
        return address, cluster

    def are_adjacent(self, left: str, right: str) -> bool:
        cluster, address = self._parse_vertex(left)
        other_cluster, other_address = self._parse_vertex(right)

        if cluster == other_cluster:
            return any(
                address[:size][::-1] + address[size:] == other_address
                for size in range(2, self.n + 1)
            )
        return self._external_neighbor(cluster, address) == (other_cluster, other_address)
