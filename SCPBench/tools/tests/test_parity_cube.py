from __future__ import annotations

import unittest

from scpbench.topologies.parity_cube import (
    ParityCubeTopology,
    parity_cube_cross_map,
)


class ParityCubeTopologyTests(unittest.TestCase):
    def test_pq3_matches_the_published_labeled_figure(self) -> None:
        graph = ParityCubeTopology(3).build_graph()
        expected_cross_edges = {
            frozenset(("000", "100")),
            frozenset(("001", "111")),
            frozenset(("010", "110")),
            frozenset(("011", "101")),
        }
        actual_cross_edges = {
            frozenset((left, right))
            for left in graph.vertices
            for right in graph.neighbors(left)
            if left[0] != right[0]
        }
        self.assertEqual(actual_cross_edges, expected_cross_edges)

    def test_recursive_cross_map_is_a_bijection(self) -> None:
        for n in range(1, 9):
            tails = [format(value, f"0{n - 1}b") for value in range(2 ** (n - 1))]
            images = [parity_cube_cross_map(tail) for tail in tails]
            self.assertEqual(len(set(images)), len(tails), f"failed at n={n}")

    def test_graph_is_symmetric_and_n_regular(self) -> None:
        for n in range(1, 8):
            graph = ParityCubeTopology(n).build_graph()
            for vertex in graph.vertices:
                self.assertEqual(len(graph.neighbors(vertex)), n)
                for neighbor in graph.neighbors(vertex):
                    self.assertIn(vertex, graph.neighbors(neighbor))

    def test_two_published_pq4_hamiltonian_cycles_are_edges(self) -> None:
        graph = ParityCubeTopology(4).build_graph()
        cycles = (
            (
                "0000", "0100", "0101", "0111", "0001", "0011",
                "1001", "1000", "1010", "1011", "1101", "1111",
                "1110", "1100", "0110", "0010", "0000",
            ),
            (
                "0000", "0001", "1011", "1001", "1111", "0111",
                "0110", "0100", "1110", "1010", "0010", "0011",
                "0101", "1101", "1100", "1000", "0000",
            ),
        )
        for cycle in cycles:
            self.assertEqual(len(set(cycle[:-1])), 16)
            for left, right in zip(cycle, cycle[1:]):
                self.assertTrue(
                    graph.has_edge(left, right),
                    f"missing published PQ_4 edge {left}-{right}",
                )


if __name__ == "__main__":
    unittest.main()
