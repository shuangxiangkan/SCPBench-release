from __future__ import annotations

from dataclasses import dataclass

from ..topology import Topology
from .burnt_pancake_graph import BurntPancakeGraphTopology
from .two_level_network import TwoLevelModuleNetworkTopology


@dataclass(frozen=True)
class HierarchicalBurntPancakeNetworkTopology(TwoLevelModuleNetworkTopology):
    """Hierarchical burnt pancake network HBP_n (Zhao, Zhang, Zhu and Chang, 2026).

    Modules are copies of the burnt pancake graph BP_n indexed by the signed
    permutations of [n]. The vertex (x, y) with x != y has the external
    neighbour (y, x), and (x, x) has the external neighbour (x^n, x^n),
    where x^n is the signed reversal of the whole of x.
    """

    n: int
    id: str = "hierarchical_burnt_pancake_network"

    def module_topology(self) -> Topology:
        return BurntPancakeGraphTopology(n=self.n)

    def diagonal_partner(self, module_vertex: str) -> str:
        module = BurntPancakeGraphTopology(n=self.n)
        return ",".join(module._flip_prefix(module_vertex.split(","), self.n))
