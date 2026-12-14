from __future__ import annotations

import sys
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology  # noqa: E402


class BubbleSortGraphTests(unittest.TestCase):
    def test_b3_has_the_expected_cycle(self) -> None:
        graph = get_topology("bubble_sort_graph", n=3).build_graph()

        self.assertEqual(len(graph.vertices), 6)
        self.assertEqual(sum(len(graph.neighbors(v)) for v in graph.vertices) // 2, 6)
        self.assertEqual(len(graph.connected_components_after_removing(set())), 1)
        self.assertTrue(all(len(graph.neighbors(v)) == 2 for v in graph.vertices))

    def test_only_adjacent_positions_may_be_swapped(self) -> None:
        topology = get_topology("bubble_sort_graph", n=3)

        self.assertTrue(topology.are_adjacent("123", "213"))
        self.assertTrue(topology.are_adjacent("123", "132"))
        self.assertFalse(topology.are_adjacent("123", "321"))

    def test_invalid_permutation_is_rejected(self) -> None:
        topology = get_topology("bubble_sort_graph", n=3)

        with self.assertRaises(ValueError):
            topology.are_adjacent("113", "123")


if __name__ == "__main__":
    unittest.main()
