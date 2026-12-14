from __future__ import annotations

import itertools
from abc import ABC, abstractmethod

from .graph import Graph


class Topology(ABC):
    id: str
    directed: bool = False

    def build_graph(self) -> Graph:
        # For directed topologies, are_adjacent(u, v) means an arc u -> v
        # and the adjacency map stores out-neighbours.
        vertices = frozenset(self.vertices())
        adjacency = {
            vertex: frozenset(
                candidate
                for candidate in vertices
                if candidate != vertex and self.are_adjacent(vertex, candidate)
            )
            for vertex in vertices
        }
        return Graph(vertices, adjacency, directed=type(self).directed)

    @abstractmethod
    def validate_vertex_label(self, vertex: str) -> None:
        raise NotImplementedError

    @abstractmethod
    def vertices(self) -> list[str]:
        raise NotImplementedError

    @abstractmethod
    def are_adjacent(self, left: str, right: str) -> bool:
        raise NotImplementedError


class UnsupportedTopology(Topology):
    """Named topology placeholder for paper catalog entries without executable semantics yet."""

    id: str = "unsupported"
    reason: str = "this topology needs a more specific executable definition"

    def validate_vertex_label(self, vertex: str) -> None:
        raise NotImplementedError(self.reason)

    def vertices(self) -> list[str]:
        raise NotImplementedError(self.reason)

    def are_adjacent(self, left: str, right: str) -> bool:
        raise NotImplementedError(self.reason)


def _binary_strings(length: int) -> list[str]:
    return ["".join(bits) for bits in itertools.product("01", repeat=length)]


def _bit_complement(bits: str) -> str:
    return "".join("1" if bit == "0" else "0" for bit in bits)


def _parse_int_tuple(label: str) -> tuple[int, ...]:
    if "," in label:
        return tuple(int(part) for part in label.split(","))
    return tuple(int(char) for char in label)


def _tuple_label(values: tuple[int, ...]) -> str:
    if all(0 <= value <= 9 for value in values):
        return "".join(str(value) for value in values)
    return ",".join(str(value) for value in values)
