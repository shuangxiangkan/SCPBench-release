from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology, normalize_parameters  # noqa: E402


class TranspositionTreeCayleyGraphTests(unittest.TestCase):
    def test_path_tree_has_bubble_sort_graph_label(self) -> None:
        topology = get_topology(
            "transposition_tree_cayley_graph",
            n=4,
            tree_edges=((1, 2), (2, 3), (3, 4)),
        )
        graph = topology.build_graph()

        self.assertEqual(len(graph.vertices), math.factorial(4))
        self.assertTrue(all(len(graph.neighbors(v)) == 3 for v in graph.vertices))
        self.assertEqual(topology.couple_number(), 1)

    def test_star_tree_has_star_graph_label(self) -> None:
        topology = get_topology(
            "transposition_tree_cayley_graph",
            n=5,
            tree_edges=((1, 2), (1, 3), (1, 4), (1, 5)),
        )

        self.assertEqual(topology.couple_number(), 0)
        self.assertTrue(topology.are_adjacent("12345", "52341"))
        self.assertFalse(topology.are_adjacent("12345", "13245"))

    def test_non_tree_edge_sets_are_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "tree_edges"):
            get_topology(
                "transposition_tree_cayley_graph",
                n=4,
                tree_edges=((1, 2), (1, 2), (3, 4)),
            )

    def test_json_edge_lists_are_normalized(self) -> None:
        parameters = normalize_parameters(
            {"n": 3, "tree_edges": [[1, 2], [2, 3]]}
        )
        topology = get_topology(
            "transposition_tree_cayley_graph",
            **parameters,
        )
        self.assertEqual(topology.tree_edges, ((1, 2), (2, 3)))


if __name__ == "__main__":
    unittest.main()
