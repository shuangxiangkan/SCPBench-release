from __future__ import annotations

from dataclasses import dataclass

from .graph import Graph


@dataclass(frozen=True)
class ConnectivitySettings:
    connectivity_type: str
    substructure: bool


def connectivity_settings(connectivity_type: str) -> ConnectivitySettings:
    settings = {
        "structure": ConnectivitySettings("structure", False),
        "substructure": ConnectivitySettings("substructure", True),
    }
    try:
        return settings[connectivity_type]
    except KeyError as exc:
        choices = ", ".join(settings)
        raise ValueError(
            f"unsupported connectivity_type {connectivity_type!r}; expected one of: {choices}"
        ) from exc


class CutEvaluator:
    """Shared structure-cut criterion used by exact search and certificates."""

    def __init__(self, graph: Graph) -> None:
        self.graph = graph
        self.order = sorted(graph.vertices)
        self.index = {vertex: i for i, vertex in enumerate(self.order)}
        self.full = (1 << len(self.order)) - 1
        self.out = [0] * len(self.order)
        self.inc = [0] * len(self.order)
        for vertex, i in self.index.items():
            for neighbor in graph.neighbors(vertex):
                j = self.index[neighbor]
                self.out[i] |= 1 << j
                self.inc[j] |= 1 << i

    def mask_of(self, vertices) -> int:
        mask = 0
        for vertex in vertices:
            mask |= 1 << self.index[vertex]
        return mask

    def is_valid_removal(self, removed: int) -> bool:
        """Return whether deletion leaves a standard structure-cut remainder."""
        remaining = self.full & ~removed
        count = remaining.bit_count()
        if count == 0:
            return False
        if count == 1:
            return True
        start = remaining & -remaining
        if self._reach(start, remaining, self.out) != remaining:
            return True
        if self.graph.directed:
            return self._reach(start, remaining, self.inc) != remaining
        return False

    def is_valid_vertex_removal(
        self,
        removed: set[str] | frozenset[str],
    ) -> bool:
        return self.is_valid_removal(self.mask_of(removed))

    def component_masks(self, remaining: int) -> list[int]:
        components = []
        left = remaining
        while left:
            start = left & -left
            component = self._reach(start, remaining, self.out)
            if self.graph.directed:
                component &= self._reach(start, remaining, self.inc)
            components.append(component)
            left &= ~component
        return components

    def component_vertex_sets(self, removed: set[str] | frozenset[str]) -> list[set[str]]:
        remaining = self.full & ~self.mask_of(removed)
        return [
            {self.order[i] for i in range(len(self.order)) if component & (1 << i)}
            for component in self.component_masks(remaining)
        ]

    def _reach(self, start: int, allowed: int, adjacency: list[int]) -> int:
        seen = start
        frontier = start
        while frontier:
            nxt = 0
            bits = frontier
            while bits:
                low = bits & -bits
                nxt |= adjacency[low.bit_length() - 1]
                bits ^= low
            frontier = nxt & allowed & ~seen
            seen |= frontier
        return seen
