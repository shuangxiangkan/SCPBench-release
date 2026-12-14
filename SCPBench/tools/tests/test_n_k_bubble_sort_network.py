from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology  # noqa: E402


class NKBubbleSortNetworkTests(unittest.TestCase):
    def test_order_degree_and_connectivity(self) -> None:
        for n, k in ((4, 1), (4, 2), (4, 3), (5, 3)):
            with self.subTest(n=n, k=k):
                graph = get_topology("n_k_bubble_sort_network", n=n, k=k).build_graph()
                self.assertEqual(len(graph.vertices), math.factorial(n) // math.factorial(n - k))
                self.assertTrue(all(len(graph.neighbors(v)) == n - 1 for v in graph.vertices))
                self.assertEqual(len(graph.connected_components_after_removing(set())), 1)

    def test_replacement_and_adjacent_swap_edges(self) -> None:
        topology = get_topology("n_k_bubble_sort_network", n=5, k=3)

        self.assertTrue(topology.are_adjacent("123", "423"))
        self.assertTrue(topology.are_adjacent("123", "213"))
        self.assertTrue(topology.are_adjacent("123", "132"))
        self.assertFalse(topology.are_adjacent("123", "321"))
        self.assertFalse(topology.are_adjacent("123", "124"))

    def test_k_one_is_complete_graph(self) -> None:
        graph = get_topology("n_k_bubble_sort_network", n=4, k=1).build_graph()

        self.assertTrue(all(len(graph.neighbors(v)) == 3 for v in graph.vertices))


if __name__ == "__main__":
    unittest.main()
