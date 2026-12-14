from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology  # noqa: E402


def edge_count(graph) -> int:
    return sum(len(graph.neighbors(vertex)) for vertex in graph.vertices) // 2


class HierarchicalPancakeNetworkTests(unittest.TestCase):
    def test_hpg_2_is_a_four_cycle(self):
        graph = get_topology("hierarchical_pancake_network", n=2).build_graph()
        self.assertEqual(len(graph.vertices), 4)
        self.assertEqual(edge_count(graph), 4)
        self.assertTrue(all(len(graph.neighbors(v)) == 2 for v in graph.vertices))

    def test_paper_order_and_degree(self):
        for n in (3, 4):
            with self.subTest(n=n):
                graph = get_topology("hierarchical_pancake_network", n=n).build_graph()
                self.assertEqual(len(graph.vertices), math.factorial(n) ** 2)
                self.assertTrue(all(len(graph.neighbors(v)) == n for v in graph.vertices))
                self.assertEqual(len(graph.connected_components_after_removing(set())), 1)

    def test_external_neighbor_rule_is_an_involution(self):
        topology = get_topology("hierarchical_pancake_network", n=3)
        self.assertTrue(topology.are_adjacent("123|231", "231|123"))
        self.assertTrue(topology.are_adjacent("123|123", "321|321"))


if __name__ == "__main__":
    unittest.main()
