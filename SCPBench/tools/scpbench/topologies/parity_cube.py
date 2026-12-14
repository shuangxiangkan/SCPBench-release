from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology, _binary_strings


def _flip(bits: list[str], index: int) -> None:
    bits[index] = "1" if bits[index] == "0" else "0"


def _crossed_pair_map(tail: str) -> str:
    """The published matching used in the base graph PQ_3."""
    bits = list(tail)
    for low_index in range(len(bits) - 1, 0, -2):
        high_index = low_index - 1
        if bits[low_index] == "1":
            _flip(bits, high_index)
    return "".join(bits)


def _parity_cross_map(tail: str) -> str:
    """Return the PQ_n cross mate of a zero-prefixed tail for n >= 4."""
    n = len(tail) + 1
    if n < 4:
        raise ValueError("the parity cross formula is defined for n >= 4")

    # The paper labels a tail as u_(n-1)...u_1. Work from that immutable
    # source while accumulating all additions in GF(2).
    source = tuple(tail)
    result = list(tail)

    def bit(coordinate: int) -> str:
        return source[len(tail) - coordinate]

    def flip_coordinate(coordinate: int) -> None:
        _flip(result, len(tail) - coordinate)

    # ceil(n/2 - 1) = floor((n-1)/2).
    for k in range(1, (n - 1) // 2 + 1):
        if bit(2 * k - 1) == "1":
            flip_coordinate(2 * k)

    if sum(bit(k) == "1" for k in range(3, n)) % 2 == 1:
        flip_coordinate(2)

    return "".join(result)


def parity_cube_cross_map(tail: str) -> str:
    """Dimension-aware recursive matching for parity cubes."""
    n = len(tail) + 1
    if n <= 2:
        return tail
    if n == 3:
        return _crossed_pair_map(tail)
    return _parity_cross_map(tail)


@dataclass(frozen=True)
class ParityCubeTopology(Topology):
    """The parity cube PQ_n of Wang and Zhao.

    PQ_1 is K_2, PQ_2 is C_4, and PQ_3 is the twisted 3-cube. For n >= 4,
    two prefixed copies of PQ_(n-1) are joined by the parity-dependent
    perfect matching from the published recursive definition.
    """

    n: int
    id: str = "parity_cube"

    def validate_vertex_label(self, vertex: str) -> None:
        if len(vertex) != self.n or any(bit not in "01" for bit in vertex):
            raise ValueError(
                f"parity_cube vertex must be a {self.n}-bit string: "
                f"{vertex!r}"
            )

    def vertices(self) -> list[str]:
        return _binary_strings(self.n)

    def are_adjacent(self, left: str, right: str) -> bool:
        self.validate_vertex_label(left)
        self.validate_vertex_label(right)
        if left == right:
            return False
        if self.n == 1:
            return True
        if left[0] == right[0]:
            return ParityCubeTopology(self.n - 1).are_adjacent(
                left[1:], right[1:]
            )
        zero_tail = left[1:] if left[0] == "0" else right[1:]
        one_tail = right[1:] if left[0] == "0" else left[1:]
        return parity_cube_cross_map(zero_tail) == one_tail
