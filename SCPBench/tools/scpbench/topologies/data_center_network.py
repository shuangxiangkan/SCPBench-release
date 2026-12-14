from __future__ import annotations

import itertools
from dataclasses import dataclass
from functools import lru_cache

from ..topology import Topology


@dataclass(frozen=True)
class DataCenterNetworkTopology(Topology):
    """DCell data center network D_{m,n} (Definition 1 of Guo et al., as in
    Ba and Zhang, arXiv:2212.13003).

    Labels are comma-separated digit strings x_m,...,x_1,x_0 with
    x_0 in {0..n-1} and x_i in {0..t_{i-1,n}} for i >= 1, where t_{0,n} = n
    and t_{i,n} = t_{i-1,n} (t_{i-1,n} + 1). D_{0,n} is K_n. For the cross
    edges at level p, the server with local id a in copy i is adjacent to
    the server with local id i in copy a + 1.
    """

    m: int
    n: int
    id: str = "data_center_network"

    def _t(self, i: int) -> int:
        t = self.n
        for _ in range(i):
            t = t * (t + 1)
        return t

    def _digit_ranges(self) -> list[int]:
        # position 0 has n values; position i >= 1 has t_{i-1,n} + 1 values
        return [self.n] + [self._t(i - 1) + 1 for i in range(1, self.m + 1)]

    def validate_vertex_label(self, vertex: str) -> None:
        parts = vertex.split(",")
        ranges = self._digit_ranges()
        if len(parts) != self.m + 1:
            raise ValueError(f"data_center_network vertex must have {self.m + 1} components: {vertex!r}")
        for pos, part in enumerate(reversed(parts)):
            if not part.isdigit() or int(part) >= ranges[pos]:
                raise ValueError(f"invalid data_center_network vertex: {vertex!r}")

    def vertices(self) -> list[str]:
        ranges = self._digit_ranges()
        combos = itertools.product(*[range(ranges[pos]) for pos in range(self.m, -1, -1)])
        return [",".join(str(d) for d in combo) for combo in combos]

    def _local_id(self, digits: list[int], p: int) -> int:
        # local id of the sub-label x_{p-1}...x_0 inside its D_{p-1,n} copy
        value = digits[0]
        for j in range(1, p):
            value += digits[j] * self._t(j - 1)
        return value

    def are_adjacent(self, left: str, right: str) -> bool:
        lu = [int(x) for x in reversed(left.split(","))]   # index i = x_i
        rv = [int(x) for x in reversed(right.split(","))]
        if lu == rv:
            return False
        p = max(i for i in range(self.m + 1) if lu[i] != rv[i])
        if any(lu[i] != rv[i] for i in range(p + 1, self.m + 1)):
            return False
        if p == 0:
            return True  # same switch: D_{0,n} is complete
        a, b = (lu, rv) if lu[p] < rv[p] else (rv, lu)
        return a[p] == self._local_id(b, p) and b[p] == self._local_id(a, p) + 1
