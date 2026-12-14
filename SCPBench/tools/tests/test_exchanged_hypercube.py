from __future__ import annotations

import sys
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology  # noqa: E402


def edge_count(graph) -> int:
    return sum(len(graph.neighbors(vertex)) for vertex in graph.vertices) // 2


class ExchangedHypercubeTests(unittest.TestCase):
    def test_eh_1_1_matches_paper_figure(self):
        graph = get_topology("exchanged_hypercube", s=1, t=1).build_graph()
        self.assertEqual(len(graph.vertices), 8)
        self.assertEqual(edge_count(graph), 8)
        self.assertTrue(all(len(graph.neighbors(v)) == 2 for v in graph.vertices))

    def test_order_size_and_two_degree_classes(self):
        graph = get_topology("exchanged_hypercube", s=2, t=3).build_graph()
        self.assertEqual(len(graph.vertices), 64)
        self.assertEqual(edge_count(graph), (2 + 3 + 2) * 2 ** (2 + 3 - 1))
        self.assertEqual({len(graph.neighbors(v)) for v in graph.vertices}, {3, 4})
        self.assertEqual(len(graph.connected_components_after_removing(set())), 1)

    def test_coordinate_classes_depend_on_last_bit(self):
        topology = get_topology("exchanged_hypercube", s=2, t=3)
        self.assertTrue(topology.are_adjacent("000000", "100000"))
        self.assertFalse(topology.are_adjacent("000001", "100001"))
        self.assertTrue(topology.are_adjacent("000001", "001001"))


if __name__ == "__main__":
    unittest.main()
