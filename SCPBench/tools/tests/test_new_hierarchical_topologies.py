from __future__ import annotations

import sys
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology  # noqa: E402


def edge_count(graph) -> int:
    return sum(len(graph.neighbors(vertex)) for vertex in graph.vertices) // 2


class NewHierarchicalTopologyTests(unittest.TestCase):
    def test_half_hypercube_small_instances_are_regular(self) -> None:
        for n in (3, 4, 5):
            with self.subTest(n=n):
                graph = get_topology("half_hypercube", n=n).build_graph()
                degree = (n + 1) // 2 + 1
                self.assertEqual(len(graph.vertices), 2**n)
                self.assertTrue(all(len(graph.neighbors(v)) == degree for v in graph.vertices))
                self.assertEqual(len(graph.connected_components_after_removing(set())), 1)

    def test_hcn_is_the_even_half_hypercube(self) -> None:
        hcn = get_topology("hierarchical_cubic_network", n=2).build_graph()
        half_cube = get_topology("half_hypercube", n=4).build_graph()

        self.assertEqual(hcn, half_cube)

    def test_hfq2_has_the_paper_degree_and_order(self) -> None:
        graph = get_topology("hierarchical_folded_cube", n=2).build_graph()

        self.assertEqual(len(graph.vertices), 16)
        self.assertEqual(edge_count(graph), 32)
        self.assertTrue(all(len(graph.neighbors(v)) == 4 for v in graph.vertices))
        self.assertEqual(len(graph.connected_components_after_removing(set())), 1)


if __name__ == "__main__":
    unittest.main()
