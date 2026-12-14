from __future__ import annotations

import unittest
import sys
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology  # noqa: E402


def edge_count(graph) -> int:
    return sum(len(graph.neighbors(vertex)) for vertex in graph.vertices) // 2


class FoldedCrossedCubeTopologyTests(unittest.TestCase):
    def test_fcq_2_is_complete(self):
        graph = get_topology("folded_crossed_cube", n=2).build_graph()
        self.assertEqual(len(graph.vertices), 4)
        self.assertEqual(edge_count(graph), 6)
        self.assertEqual({len(graph.neighbors(v)) for v in graph.vertices}, {3})

    def test_order_size_and_degree_match_paper(self):
        for n in range(3, 7):
            with self.subTest(n=n):
                graph = get_topology("folded_crossed_cube", n=n).build_graph()
                self.assertEqual(len(graph.vertices), 2**n)
                self.assertEqual(edge_count(graph), (n + 1) * 2 ** (n - 1))
                self.assertEqual({len(graph.neighbors(v)) for v in graph.vertices}, {n + 1})

    def test_complement_edges_are_present(self):
        topology = get_topology("folded_crossed_cube", n=5)
        self.assertTrue(topology.are_adjacent("00101", "11010"))


if __name__ == "__main__":
    unittest.main()
