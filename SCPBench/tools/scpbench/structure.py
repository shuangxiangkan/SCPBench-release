from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass

from .graph import Graph


@dataclass(frozen=True)
class StructureCopy:
    vertices: frozenset[str]
    center: str | None = None
    leaves: tuple[str, ...] = ()
    ordered_vertices: tuple[str, ...] = ()

    def to_certificate_object(self) -> dict:
        if self.center is None:
            vertices = list(self.ordered_vertices) if self.ordered_vertices else sorted(self.vertices)
            return {"vertices": vertices}
        return {
            "center": self.center,
            "leaves": list(self.leaves),
            "vertices": sorted(self.vertices),
        }


class Structure(ABC):
    id: str

    @abstractmethod
    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        raise NotImplementedError

    def pattern_graph(self) -> Graph:
        """The abstract structure H itself, as a small graph.

        This is what makes substructure connectivity generic: given H, the
        substructure layer enumerates the connected subgraphs of H and looks
        for copies of each. A recognizer that cannot describe its own H
        cannot be used for kappa_s.
        """
        raise NotImplementedError(f"{self.id} does not describe its pattern graph")

    @abstractmethod
    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        raise NotImplementedError

    def _vertices_from_data(self, graph: Graph, data: dict, expected_count: int) -> tuple[str, ...]:
        vertices = data.get("vertices")
        if not isinstance(vertices, list) or len(vertices) != expected_count:
            raise ValueError(f"{self.id} copy must contain exactly {expected_count} vertices")
        if not all(isinstance(vertex, str) and graph.has_vertex(vertex) for vertex in vertices):
            raise ValueError(f"invalid {self.id} vertices: {vertices!r}")
        if len(set(vertices)) != expected_count:
            raise ValueError(f"{self.id} copy repeats vertices")
        return tuple(vertices)

    def _induced_degrees(self, graph: Graph, vertices: tuple[str, ...]) -> dict[str, int]:
        selected = set(vertices)
        return {
            vertex: sum(1 for neighbor in graph.neighbors(vertex) if neighbor in selected)
            for vertex in selected
        }

    def _induced_edge_count(self, graph: Graph, vertices: tuple[str, ...]) -> int:
        return sum(self._induced_degrees(graph, vertices).values()) // 2


class UnsupportedStructure(Structure):
    """Named structure placeholder for catalog entries outside the current undirected checker."""

    id: str = "unsupported"
    reason: str = "this structure needs a more specific executable recognizer"

    def enumerate_copies(self, graph: Graph) -> list[StructureCopy]:
        raise NotImplementedError(self.reason)

    def validate_copy(self, graph: Graph, data: dict) -> StructureCopy:
        raise NotImplementedError(self.reason)
