from __future__ import annotations

import sys
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology  # noqa: E402


class DivideAndSwapKAryNCubeTests(unittest.TestCase):
    def test_small_instances_have_paper_order_and_degree(self) -> None:
        for n, k in ((1, 4), (2, 4), (2, 6), (4, 4)):
            with self.subTest(n=n, k=k):
                graph = get_topology("divide_and_swap_k_ary_n_cube", n=n, k=k).build_graph()
                degree = n.bit_length() + 1
                self.assertEqual(len(graph.vertices), k**n)
                self.assertTrue(all(len(graph.neighbors(v)) == degree for v in graph.vertices))
                self.assertEqual(len(graph.connected_components_after_removing(set())), 1)

    def test_neighbor_types(self) -> None:
        topology = get_topology("divide_and_swap_k_ary_n_cube", n=2, k=4)

        self.assertTrue(topology.are_adjacent("01", "11"))
        self.assertTrue(topology.are_adjacent("01", "31"))
        self.assertTrue(topology.are_adjacent("01", "10"))
        self.assertFalse(topology.are_adjacent("01", "02"))

    def test_multi_digit_symbols_use_comma_labels(self) -> None:
        topology = get_topology("divide_and_swap_k_ary_n_cube", n=2, k=12)

        self.assertTrue(topology.are_adjacent("0,11", "11,0"))
        self.assertTrue(topology.are_adjacent("10,1", "11,1"))


if __name__ == "__main__":
    unittest.main()
