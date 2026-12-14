from __future__ import annotations

import itertools
from dataclasses import dataclass

from ..graph import Graph
from ..structure import Structure, StructureCopy


@dataclass(frozen=True)
class TwoStepStarStructure(Structure):
    leaves: int

    @property
    def id(self) -> str:
        return f"T_{self.leaves}"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        # A copy of T_l in the host graph is any subgraph isomorphic to T_l:
        # a center, l distinct middle vertices adjacent to the center, and l
        # distinct leaves matched one-to-one to the middles. Copies are
        # subgraphs, not induced subgraphs, so extra host edges among the
        # selected vertices are allowed. Copies are deduplicated by vertex
        # set because the exact checker deletes vertex sets.
        seen: set[frozenset[str]] = set()
        copies: list[StructureCopy] = []
        for center in sorted(graph.vertices):
            neighbors = sorted(graph.neighbors(center))
            for middles in itertools.combinations(neighbors, self.leaves):
                self._match_leaves(graph, center, middles, 0, set(), seen, copies)
        return copies

    def pattern_graph(self) -> Graph:
        adjacency: dict[str, set[str]] = {"h0": set()}
        for i in range(self.leaves):
            mid, leaf = f"m{i}", f"l{i}"
            adjacency["h0"].add(mid)
            adjacency.setdefault(mid, set()).update({"h0", leaf})
            adjacency.setdefault(leaf, set()).add(mid)
        return Graph(frozenset(adjacency), {k: frozenset(v) for k, v in adjacency.items()})

    def _match_leaves(
        self,
        graph: Graph,
        center: str,
        middles: tuple[str, ...],
        index: int,
        chosen: set[str],
        seen: set[frozenset[str]],
        copies: list[StructureCopy],
    ) -> None:
        if index == len(middles):
            vertices = frozenset((center, *middles, *chosen))
            if vertices not in seen:
                seen.add(vertices)
                copies.append(StructureCopy(vertices))
            return
        forbidden = {center, *middles}
        for leaf in sorted(graph.neighbors(middles[index])):
            if leaf not in forbidden and leaf not in chosen:
                chosen.add(leaf)
                self._match_leaves(graph, center, middles, index + 1, chosen, seen, copies)
                chosen.remove(leaf)

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        vertices = self._vertices_from_data(graph, data, 1 + 2 * self.leaves)
        if not self._contains_two_step_star(graph, vertices):
            raise ValueError(
                f"{self.id} vertices must contain a spanning two-step star as a subgraph"
            )
        return StructureCopy(frozenset(vertices))

    def _contains_two_step_star(self, graph: Graph, vertices: tuple[str, ...]) -> bool:
        selected = set(vertices)
        for center in selected:
            middles_pool = [v for v in graph.neighbors(center) if v in selected]
            for middles in itertools.combinations(sorted(middles_pool), self.leaves):
                rest = selected - {center, *middles}
                if len(rest) != self.leaves:
                    continue
                if self._can_match(graph, list(middles), rest):
                    return True
        return False

    def _can_match(self, graph: Graph, middles: list[str], leaves: set[str]) -> bool:
        if not middles:
            return not leaves
        middle = middles[0]
        for leaf in sorted(leaves):
            if graph.has_edge(middle, leaf):
                if self._can_match(graph, middles[1:], leaves - {leaf}):
                    return True
        return False
