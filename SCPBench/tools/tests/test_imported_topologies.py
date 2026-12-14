from __future__ import annotations

import sys
import unittest
from collections.abc import Callable
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.registry import get_topology  # noqa: E402


class ImportedTopologyTests(unittest.TestCase):
    def assert_regular(self, topology_id: str, parameters: dict, order: int, degree: int) -> None:
        graph = get_topology(topology_id, **parameters).build_graph()
        self.assertEqual(len(graph.vertices), order)
        self.assertTrue(all(len(graph.neighbors(v)) == degree for v in graph.vertices))
        self.assertEqual(len(graph.connected_components_after_removing(set())), 1)

    def test_regular_networks_match_paper_invariants(self) -> None:
        cases = [
            ("augmented_k_ary_n_cube", {"n": 2, "k": 4}, 16, 6),
            ("torus_network", {"m": 3, "n": 4}, 12, 4),
            ("hierarchical_star_network", {"n": 3}, 36, 3),
            ("bicube_network", {"n": 5}, 32, 5),
            ("q_plus_cayley_graph", {"n": 6, "q": 5}, 64, 7),
            ("enhanced_hypercube", {"n": 5, "k": 2}, 32, 6),
            ("spined_cube", {"n": 5}, 32, 5),
            ("varietal_hypercube", {"n": 5}, 32, 5),
            ("fixed_z_cube", {"n": 5, "k": 2}, 32, 5),
        ]
        for topology_id, parameters, order, degree in cases:
            with self.subTest(topology=topology_id):
                self.assert_regular(topology_id, parameters, order, degree)

    def test_complete_bipartite_parts_have_opposite_degrees(self) -> None:
        graph = get_topology("complete_bipartite_graph", n1=2, n2=3).build_graph()
        self.assertEqual(len(graph.vertices), 5)
        self.assertTrue(all(len(graph.neighbors(f"L:{i}")) == 3 for i in range(2)))
        self.assertTrue(all(len(graph.neighbors(f"R:{i}")) == 2 for i in range(3)))

    def test_cartesian_product_generator(self) -> None:
        graph = get_topology(
            "graph_product",
            product_type="cartesian",
            n1=2,
            n2=2,
            edges1=((0, 1),),
            edges2=((0, 1),),
        ).build_graph()
        self.assertEqual(len(graph.vertices), 4)
        self.assertTrue(all(len(graph.neighbors(v)) == 2 for v in graph.vertices))

    def assert_matches_recursive_definition(
        self,
        topology_id: str,
        parameters: dict,
        dimension: int,
        cross: Callable[[str, int], str],
    ) -> None:
        expected_edges = {("0", "1")}
        for current_dimension in range(2, dimension + 1):
            expected_edges = {
                tuple(sorted((prefix + left, prefix + right)))
                for prefix in "01"
                for left, right in expected_edges
            }
            suffixes = [
                format(value, f"0{current_dimension - 1}b")
                for value in range(2 ** (current_dimension - 1))
            ]
            expected_edges.update(
                tuple(
                    sorted(
                        (
                            "0" + suffix,
                            "1" + cross(suffix, current_dimension),
                        )
                    )
                )
                for suffix in suffixes
            )

        graph = get_topology(
            topology_id,
            n=dimension,
            **parameters,
        ).build_graph()
        actual_edges = {
            tuple(sorted((left, right)))
            for left in graph.vertices
            for right in graph.neighbors(left)
            if left < right
        }
        self.assertEqual(actual_edges, expected_edges)

    def test_new_cube_generators_match_published_recursions(self) -> None:
        def spined_cross(suffix: str, dimension: int) -> str:
            bits = list(suffix)
            if dimension in {3, 4}:
                bits[0] = str(int(bits[0]) ^ int(bits[-1]))
            elif dimension >= 5:
                original = tuple(bits)
                bits[0] = str(int(original[0]) ^ int(original[-2]))
                bits[1] = str(int(original[1]) ^ int(original[-1]))
            return "".join(bits)

        def varietal_cross(suffix: str, dimension: int) -> str:
            bits = list(suffix)
            if dimension % 3 == 0:
                bits[1] = str(int(bits[1]) ^ int(bits[0]))
            return "".join(bits)

        for dimension in range(1, 8):
            with self.subTest(topology="spined_cube", n=dimension):
                self.assert_matches_recursive_definition(
                    "spined_cube", {}, dimension, spined_cross
                )
            with self.subTest(topology="varietal_hypercube", n=dimension):
                self.assert_matches_recursive_definition(
                    "varietal_hypercube", {}, dimension, varietal_cross
                )

        for k in range(5):
            def fixed_z_cross(
                suffix: str,
                _dimension: int,
                *,
                fixed_k: int = k,
            ) -> str:
                width = (
                    0
                    if len(suffix) <= fixed_k
                    else min(fixed_k, len(suffix) - fixed_k)
                )
                bits = list(suffix)
                original = tuple(bits)
                for index in range(width):
                    bits[index] = str(
                        int(original[index])
                        ^ int(original[-width + index])
                    )
                return "".join(bits)

            for dimension in range(1, 8):
                with self.subTest(
                    topology="fixed_z_cube", n=dimension, k=k
                ):
                    self.assert_matches_recursive_definition(
                        "fixed_z_cube",
                        {"k": k},
                        dimension,
                        fixed_z_cross,
                    )

if __name__ == "__main__":
    unittest.main()
