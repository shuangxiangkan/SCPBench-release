from __future__ import annotations

from abc import abstractmethod

from ..graph import Graph
from ..topology import Topology


class TwoLevelModuleNetworkTopology(Topology):
    """Two-level network whose modules are indexed by the vertices of the module graph.

    A vertex is a pair (x, y) of module-graph vertices, written ``x|y``: the
    module is x and the address inside the module is y. Inside module x the
    vertices (x, y) and (x, y') are adjacent exactly when y and y' are
    adjacent in the module graph. Every vertex has one external neighbour:
    (y, x) when x != y, and (g(x), g(x)) when x = y, where g is a
    fixed-point-free involution of the module vertices supplied by the
    subclass. Hierarchical pancake, star and burnt pancake networks are all
    of this form; the subclass fixes the module graph and g.
    """

    @abstractmethod
    def module_topology(self) -> Topology:
        raise NotImplementedError

    @abstractmethod
    def diagonal_partner(self, module_vertex: str) -> str:
        raise NotImplementedError

    @staticmethod
    def _split(vertex: str) -> tuple[str, str]:
        parts = vertex.split("|")
        if len(parts) != 2:
            raise ValueError(f"invalid two-level vertex: {vertex!r}")
        return parts[0], parts[1]

    def validate_vertex_label(self, vertex: str) -> None:
        cluster, address = self._split(vertex)
        module = self.module_topology()
        module.validate_vertex_label(cluster)
        module.validate_vertex_label(address)

    def vertices(self) -> list[str]:
        labels = self.module_topology().vertices()
        return [f"{cluster}|{address}" for cluster in labels for address in labels]

    def external_neighbor(self, vertex: str) -> str:
        cluster, address = self._split(vertex)
        if cluster == address:
            partner = self.diagonal_partner(cluster)
            return f"{partner}|{partner}"
        return f"{address}|{cluster}"

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        cluster, address = self._split(left)
        other_cluster, other_address = self._split(right)
        if cluster == other_cluster:
            return self.module_topology().are_adjacent(address, other_address)
        return self.external_neighbor(left) == right

    def build_graph(self) -> Graph:
        module = self.module_topology().build_graph()
        adjacency: dict[str, set[str]] = {}
        for cluster in module.vertices:
            for address in module.vertices:
                vertex = f"{cluster}|{address}"
                neighbours = {f"{cluster}|{other}" for other in module.neighbors(address)}
                neighbours.add(self.external_neighbor(vertex))
                adjacency[vertex] = neighbours
        for vertex, neighbours in adjacency.items():
            for other in neighbours:
                if vertex not in adjacency[other]:
                    raise ValueError("external neighbour rule is not symmetric")
        vertices = frozenset(adjacency)
        return Graph(vertices, {v: frozenset(n) for v, n in adjacency.items()})
