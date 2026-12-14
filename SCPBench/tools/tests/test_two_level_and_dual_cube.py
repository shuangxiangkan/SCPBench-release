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


class HierarchicalBurntPancakeNetworkTests(unittest.TestCase):
    def test_paper_order_degree_and_size(self):
        # (n+1)-regular with (2^n n!)^2 vertices and 2^(2n-1) n! (n+1)! edges.
        for n in (1, 2):
            with self.subTest(n=n):
                graph = get_topology("hierarchical_burnt_pancake_network", n=n).build_graph()
                order = (2**n * math.factorial(n)) ** 2
                self.assertEqual(len(graph.vertices), order)
                self.assertTrue(all(len(graph.neighbors(v)) == n + 1 for v in graph.vertices))
                self.assertEqual(
                    edge_count(graph),
                    2 ** (2 * n - 1) * math.factorial(n) * math.factorial(n + 1),
                )
                self.assertEqual(len(graph.connected_components_after_removing(set())), 1)

    def test_external_neighbor_rule(self):
        topology = get_topology("hierarchical_burnt_pancake_network", n=2)
        self.assertTrue(topology.are_adjacent("+1,+2|-2,+1", "-2,+1|+1,+2"))
        self.assertTrue(topology.are_adjacent("+1,+2|+1,+2", "-2,-1|-2,-1"))
        self.assertFalse(topology.are_adjacent("+1,+2|+1,+2", "+1,+2|+2,+1"))

    def test_fast_graph_matches_adjacency_rule(self):
        topology = get_topology("hierarchical_burnt_pancake_network", n=2)
        graph = topology.build_graph()
        for left in graph.vertices:
            for right in graph.vertices:
                if left != right:
                    self.assertEqual(
                        right in graph.neighbors(left), topology.are_adjacent(left, right)
                    )

    def test_modules_are_burnt_pancake_graphs(self):
        graph = get_topology("hierarchical_burnt_pancake_network", n=2).build_graph()
        module = get_topology("burnt_pancake_graph", n=2).build_graph()
        cluster = "+1,+2"
        for address in module.vertices:
            inside = {
                other.split("|")[1]
                for other in graph.neighbors(f"{cluster}|{address}")
                if other.split("|")[0] == cluster
            }
            self.assertEqual(inside, set(module.neighbors(address)))


class GenericTwoLevelConstructionTests(unittest.TestCase):
    """The generic two-level class reproduces the existing hierarchical generators."""

    def _generic(self, module_id: str, n: int):
        from scpbench.topologies.two_level_network import TwoLevelModuleNetworkTopology

        module = get_topology(module_id, n=n)

        class Generic(TwoLevelModuleNetworkTopology):
            id = "generic_two_level"

            def module_topology(self):
                return module

            def diagonal_partner(self, module_vertex: str) -> str:
                if module_id == "pancake_graph":
                    return module_vertex[::-1]
                return module_vertex[-1] + module_vertex[1:-1] + module_vertex[0]

        return Generic().build_graph()

    def test_matches_hierarchical_pancake_and_star_networks(self):
        for module_id, network_id in (
            ("pancake_graph", "hierarchical_pancake_network"),
            ("star_graph", "hierarchical_star_network"),
        ):
            with self.subTest(network=network_id):
                expected = get_topology(network_id, n=3).build_graph()
                actual = self._generic(module_id, 3)
                self.assertEqual(actual.vertices, expected.vertices)
                self.assertEqual(actual.adjacency, expected.adjacency)


class HierarchicalCubicDefinitionTests(unittest.TestCase):
    """Definition 10 of Zhao et al. (2026) gives the graph of the HCN_n generator."""

    def test_two_level_definition_is_isomorphic_to_generator(self):
        try:
            import networkx as nx
        except ImportError:
            self.skipTest("networkx is not installed")
        from scpbench.topologies.two_level_network import TwoLevelModuleNetworkTopology

        def as_networkx(graph):
            result = nx.Graph()
            result.add_nodes_from(graph.vertices)
            for vertex in graph.vertices:
                for other in graph.neighbors(vertex):
                    result.add_edge(vertex, other)
            return result

        for n in (2, 3):
            module = get_topology("hypercube", n=n)

            class Direct(TwoLevelModuleNetworkTopology):
                id = "direct_hierarchical_cubic"

                def module_topology(self):
                    return module

                def diagonal_partner(self, module_vertex: str) -> str:
                    return "".join("1" if bit == "0" else "0" for bit in module_vertex)

            with self.subTest(n=n):
                direct = as_networkx(Direct().build_graph())
                generated = as_networkx(
                    get_topology("hierarchical_cubic_network", n=n).build_graph()
                )
                self.assertTrue(nx.is_isomorphic(direct, generated))


class DualCubeTests(unittest.TestCase):
    def test_paper_order_and_degree(self):
        for n in (2, 3, 4):
            with self.subTest(n=n):
                graph = get_topology("dual_cube", n=n).build_graph()
                self.assertEqual(len(graph.vertices), 2 ** (2 * n - 1))
                self.assertTrue(all(len(graph.neighbors(v)) == n for v in graph.vertices))
                self.assertEqual(len(graph.connected_components_after_removing(set())), 1)

    def test_adjacency_rule_of_the_source(self):
        topology = get_topology("dual_cube", n=3)
        self.assertTrue(topology.are_adjacent("00000", "00001"))
        self.assertTrue(topology.are_adjacent("00000", "10000"))
        self.assertTrue(topology.are_adjacent("00000", "01000"))
        self.assertFalse(topology.are_adjacent("00000", "00100"))
        self.assertTrue(topology.are_adjacent("00001", "00101"))
        self.assertFalse(topology.are_adjacent("00001", "10001"))

    def test_figure_of_the_source(self):
        # Fig. 7 of Zhao et al. draws the class-0 cluster {00000, 10000, 01000, 11000}.
        graph = get_topology("dual_cube", n=3).build_graph()
        self.assertEqual(
            set(graph.neighbors("00000")), {"10000", "01000", "00001"}
        )


if __name__ == "__main__":
    unittest.main()
