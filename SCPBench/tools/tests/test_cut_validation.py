from __future__ import annotations

import sys
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

from scpbench.exact import compute_exact_structure_connectivity  # noqa: E402
from scpbench.registry import get_structure, get_topology  # noqa: E402
from scpbench.verifier import (  # noqa: E402
    VerificationError,
    verify_certificate,
)


def certificate_from_result(result, connectivity_type: str = "structure") -> dict:
    return {
        "benchmark_id": "round-trip",
        "graph": {
            "family": result.topology,
            "parameters": result.topology_parameters,
        },
        "fault_structure": result.structure,
        "structure_parameters": result.structure_parameters,
        "connectivity_type": connectivity_type,
        "claimed_structure_count": result.exact_value,
        "structures": [copy.to_certificate_object() for copy in result.witness],
    }


class CutValidationTests(unittest.TestCase):
    def test_fixed_star_aliases_match_canonical_family(self) -> None:
        graph = get_topology("hypercube", n=3).build_graph()
        for leaves in (1, 2, 3):
            with self.subTest(leaves=leaves):
                alias = get_structure(f"K_1,{leaves}").enumerate_copies(graph)
                canonical = get_structure("K_1,m", m=leaves).enumerate_copies(graph)
                self.assertEqual(alias, canonical)

    def test_c4_alias_matches_canonical_cycle_family(self) -> None:
        graph = get_topology("hypercube", n=3).build_graph()
        alias = get_structure("C4").enumerate_copies(graph)
        canonical = get_structure("C_l", l=4).enumerate_copies(graph)
        self.assertEqual(alias, canonical)

    def test_overlapping_exact_witness_passes_certificate_verifier(self) -> None:
        result = compute_exact_structure_connectivity(
            "hypercube", "K_1,2", n=5, max_cut_size=3
        )
        self.assertEqual(result.exact_value, 3)
        witness_sets = [set(copy.vertices) for copy in result.witness]
        self.assertTrue(
            any(
                left & right
                for i, left in enumerate(witness_sets)
                for right in witness_sets[i + 1 :]
            )
        )

        verified = verify_certificate(certificate_from_result(result))
        self.assertEqual(verified.structure_count, 3)
        self.assertEqual(verified.connectivity_type, "structure")

    def test_disjoint_mode_remains_an_explicit_nonstandard_option(self) -> None:
        result = compute_exact_structure_connectivity(
            "hypercube", "K_1,2", n=5, max_cut_size=3
        )
        certificate = certificate_from_result(result)
        certificate["require_disjoint"] = True
        with self.assertRaisesRegex(VerificationError, "not pairwise vertex-disjoint"):
            verify_certificate(certificate)

    def test_deleting_every_vertex_is_not_a_structure_cut(self) -> None:
        result = compute_exact_structure_connectivity(
            "hypercube", "C4", n=2, max_cut_size=1
        )
        self.assertIsNone(result.exact_value)

        certificate = {
            "graph": {"family": "hypercube", "n": 2},
            "fault_structure": "C4",
            "structures": [{"vertices": ["00", "01", "10", "11"]}],
        }
        with self.assertRaisesRegex(VerificationError, "removing all vertices"):
            verify_certificate(certificate)

    def test_parameterized_topology_and_structure_round_trip(self) -> None:
        result = compute_exact_structure_connectivity(
            "k_ary_n_cube",
            "P_l",
            max_cut_size=2,
            topology_parameters={"n": 2, "k": 3},
            structure_parameters={"l": 3},
        )
        self.assertEqual(result.exact_value, 2)
        verified = verify_certificate(certificate_from_result(result))
        self.assertEqual(verified.structure_count, 2)

    def test_substructure_round_trip(self) -> None:
        result = compute_exact_structure_connectivity(
            "hypercube",
            "K_1,2",
            n=3,
            max_cut_size=2,
            substructure=True,
        )
        self.assertEqual(result.exact_value, 2)
        verified = verify_certificate(certificate_from_result(result, "substructure"))
        self.assertEqual(verified.connectivity_type, "substructure")

    def test_directed_topology_uses_strong_connectivity(self) -> None:
        result = compute_exact_structure_connectivity(
            "directed_k_ary_n_cube",
            "directed_path",
            max_cut_size=2,
            topology_parameters={"n": 2, "k": 3},
            structure_parameters={"l": 2},
        )
        self.assertEqual(result.exact_value, 2)
        verified = verify_certificate(certificate_from_result(result))
        self.assertEqual(verified.structure_count, 2)

    def test_directed_cycle_certificate_preserves_and_recovers_order(self) -> None:
        result = compute_exact_structure_connectivity(
            "directed_k_ary_n_cube",
            "directed_cycle",
            max_cut_size=1,
            topology_parameters={"n": 3, "k": 3},
            structure_parameters={"l": 9},
        )
        certificate = certificate_from_result(result)
        verify_certificate(certificate)
        certificate["structures"][0]["vertices"].sort()
        verify_certificate(certificate)

    def test_json_array_parameters_are_normalized_to_tuples(self) -> None:
        certificate = {
            "graph": {
                "family": "graph_product",
                "parameters": {
                    "product_type": "cartesian",
                    "n1": 2,
                    "n2": 2,
                    "edges1": [[0, 1]],
                    "edges2": [[0, 1]],
                },
            },
            "fault_structure": "K_1",
            "structures": [{"vertices": ["0|0"]}, {"vertices": ["1|1"]}],
        }
        verified = verify_certificate(certificate)
        self.assertEqual(verified.structure_count, 2)

    def test_combination_budget_stops_exact_search(self) -> None:
        result = compute_exact_structure_connectivity(
            "hypercube", "K_1", n=4, max_combinations=10
        )
        self.assertEqual(result.status, "budget_exhausted")
        self.assertEqual(result.checked_combinations, 10)
        self.assertIsNone(result.exact_value)
        self.assertEqual(result.proven_lower_bound, 1)
        self.assertEqual(result.best_upper_bound, 4)
        self.assertEqual(len(result.witness), 4)
        analysis = result.witness_analyses[0]
        self.assertEqual(analysis.component_sizes[0], 1)
        self.assertEqual(
            analysis.boundary_vertices,
            analysis.removed_boundary_vertices,
        )

    def test_exact_search_can_return_multiple_analyzed_witnesses(self) -> None:
        result = compute_exact_structure_connectivity(
            "hypercube",
            "K_1",
            n=3,
            max_cut_size=3,
            max_witnesses=3,
        )
        self.assertEqual(result.exact_value, 3)
        self.assertEqual(result.proven_lower_bound, 3)
        self.assertEqual(result.best_upper_bound, 3)
        self.assertEqual(len(result.witnesses), 3)
        self.assertEqual(len(result.witness_analyses), 3)
        self.assertTrue(
            all(
                analysis.isolated_vertices
                for analysis in result.witness_analyses
            )
        )

    def test_local_metrics_capture_lower_bound_ingredients(self) -> None:
        result = compute_exact_structure_connectivity(
            "hypercube",
            "K_1,m",
            topology_parameters={"n": 4},
            structure_parameters={"m": 2},
            max_cut_size=2,
        )

        profile = result.local_metrics
        self.assertIsNotNone(profile)
        self.assertEqual(profile.regular_degree, 4)
        self.assertEqual(profile.maximum_copy_vertex_count, 3)
        self.assertEqual(
            profile.maximum_anchor_boundary_coverage_per_copy,
            2,
        )
        self.assertEqual(profile.connected_boundary_minima[2], 6)
        self.assertGreaterEqual(
            profile.connected_boundary_complete_through_size,
            3,
        )

    def test_exact_checker_normalizes_json_array_parameters(self) -> None:
        result = compute_exact_structure_connectivity(
            "circulant_graph",
            "K_1",
            topology_parameters={"n": 6, "jumps": [1, 2]},
            max_cut_size=5,
        )
        self.assertEqual(result.status, "exact")
        self.assertEqual(result.topology_parameters["jumps"], (1, 2))


if __name__ == "__main__":
    unittest.main()
