from __future__ import annotations

from .structure import Structure
from .structures.clique import CliqueStructure
from .structures.connected_graph_h import ConnectedGraphHStructure
from .structures.cycle import CycleStructure
from .structures.directed_cycle import DirectedCycleStructure
from .structures.directed_in_star import DirectedInStarStructure
from .structures.directed_path import DirectedPathStructure
from .structures.path import PathStructure
from .structures.single_vertex import SingleVertexStructure
from .structures.star import StarStructure
from .structures.two_step_star import TwoStepStarStructure
from .topologies.alternating_group_graph import AlternatingGroupGraphTopology
from .topologies.arrangement_graph import ArrangementGraphTopology
from .topologies.augmented_cube import AugmentedCubeTopology
from .topologies.augmented_k_ary_n_cube import AugmentedKAryNCubeTopology
from .topologies.balanced_hypercube import BalancedHypercubeTopology
from .topologies.bcdc_network import BCDCNetworkTopology
from .topologies.bicube_network import BicubeNetworkTopology
from .topologies.bubble_sort_graph import BubbleSortGraphTopology
from .topologies.bubble_sort_star_graph import BubbleSortStarGraphTopology
from .topologies.burnt_pancake_graph import BurntPancakeGraphTopology
from .topologies.circulant_graph import CirculantGraphTopology
from .topologies.complete_bipartite_graph import CompleteBipartiteGraphTopology
from .topologies.crossed_cube import CrossedCubeTopology
from .topologies.data_center_network import DataCenterNetworkTopology
from .topologies.directed_k_ary_n_cube import DirectedKAryNCubeTopology
from .topologies.divide_and_swap_cube import DivideAndSwapCubeTopology
from .topologies.dual_cube import DualCubeTopology
from .topologies.divide_and_swap_k_ary_n_cube import DivideAndSwapKAryNCubeTopology
from .topologies.enhanced_hypercube import EnhancedHypercubeTopology
from .topologies.exchanged_hypercube import ExchangedHypercubeTopology
from .topologies.folded_divide_and_swap_cube import FoldedDivideAndSwapCubeTopology
from .topologies.folded_hypercube import FoldedHypercubeTopology
from .topologies.folded_crossed_cube import FoldedCrossedCubeTopology
from .topologies.folded_locally_twisted_cube import FoldedLocallyTwistedCubeTopology
from .topologies.fixed_z_cube import FixedZCubeTopology
from .topologies.fully_connected_cubic_network import FullyConnectedCubicNetworkTopology
from .topologies.graph_product import GraphProductTopology
from .topologies.half_hypercube import HalfHypercubeTopology
from .topologies.hierarchical_burnt_pancake_network import (
    HierarchicalBurntPancakeNetworkTopology,
)
from .topologies.hierarchical_cubic_network import HierarchicalCubicNetworkTopology
from .topologies.hierarchical_folded_cube import HierarchicalFoldedCubeTopology
from .topologies.hierarchical_pancake_network import HierarchicalPancakeNetworkTopology
from .topologies.hierarchical_star_network import HierarchicalStarNetworkTopology
from .topologies.hypercube import HypercubeTopology
from .topologies.hypercube_like_network import HypercubeLikeNetworkTopology
from .topologies.k_ary_n_cube import KAryNCubeTopology
from .topologies.locally_twisted_cube import LocallyTwistedCubeTopology
from .topologies.mobius_cube import MobiusCubeTopology
from .topologies.modified_bubble_sort_graph import ModifiedBubbleSortGraphTopology
from .topologies.n_k_star_graph import NKStarGraphTopology
from .topologies.n_k_bubble_sort_network import NKBubbleSortNetworkTopology
from .topologies.pancake_graph import PancakeGraphTopology
from .topologies.parity_cube import ParityCubeTopology
from .topologies.q_plus_cayley_graph import QPlusCayleyGraphTopology
from .topologies.split_star_network import SplitStarNetworkTopology
from .topologies.spined_cube import SpinedCubeTopology
from .topologies.star_graph import StarGraphTopology
from .topologies.strong_exchanged_hypercube import StrongExchangedHypercubeTopology
from .topologies.twisted_hypercube import TwistedHypercubeTopology
from .topologies.transposition_tree_cayley_graph import TranspositionTreeCayleyGraphTopology
from .topologies.varietal_hypercube import VarietalHypercubeTopology
from .topologies.torus_network import TorusNetworkTopology
from .topologies.wheel_network import WheelTopology
from .topologies.wk_recursive_network import WKRecursiveNetworkTopology
from .topology import Topology


def normalize_parameters(parameters: dict[str, object]) -> dict[str, object]:
    return {str(key): _normalize_parameter(value) for key, value in parameters.items()}


def _normalize_parameter(value: object) -> object:
    if isinstance(value, list):
        return tuple(_normalize_parameter(item) for item in value)
    if isinstance(value, dict):
        return {str(key): _normalize_parameter(item) for key, item in value.items()}
    return value


def get_topology(topology_id: str, **parameters: object) -> Topology:
    n = parameters.get("n")
    if topology_id == "hypercube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("hypercube requires positive integer parameter n")
        return HypercubeTopology(n=n)
    if topology_id == "augmented_cube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("augmented_cube requires positive integer parameter n")
        return AugmentedCubeTopology(n=n)
    if topology_id == "augmented_k_ary_n_cube":
        k = parameters.get("k")
        if not isinstance(n, int) or n < 1 or not isinstance(k, int) or k < 3:
            raise ValueError("augmented_k_ary_n_cube requires n >= 1 and k >= 3")
        return AugmentedKAryNCubeTopology(n=n, k=k)
    if topology_id == "folded_hypercube":
        if not isinstance(n, int) or n < 2:
            raise ValueError("folded_hypercube requires integer parameter n >= 2")
        return FoldedHypercubeTopology(n=n)
    if topology_id == "enhanced_hypercube":
        k = parameters.get("k")
        if not isinstance(n, int) or not isinstance(k, int) or not (1 <= k <= n):
            raise ValueError("enhanced_hypercube requires integers 1 <= k <= n")
        return EnhancedHypercubeTopology(n=n, k=k)
    if topology_id == "folded_crossed_cube":
        if not isinstance(n, int) or n < 2:
            raise ValueError("folded_crossed_cube requires integer parameter n >= 2")
        return FoldedCrossedCubeTopology(n=n)
    if topology_id == "k_ary_n_cube":
        k = parameters.get("k")
        if not isinstance(n, int) or n < 1 or not isinstance(k, int) or k < 2:
            raise ValueError("k_ary_n_cube requires integer parameters n >= 1 and k >= 2")
        return KAryNCubeTopology(n=n, k=k)
    if topology_id == "graph_product":
        product_type = parameters.get("product_type")
        n1 = parameters.get("n1")
        n2 = parameters.get("n2")
        edges1 = parameters.get("edges1", ())
        edges2 = parameters.get("edges2", ())
        if product_type not in {"cartesian", "lexicographic", "join"}:
            raise ValueError("graph_product product_type must be cartesian, lexicographic or join")
        if not isinstance(n1, int) or not isinstance(n2, int) or n1 < 1 or n2 < 1:
            raise ValueError("graph_product requires positive factor orders n1 and n2")
        if not isinstance(edges1, tuple) or not isinstance(edges2, tuple):
            raise ValueError("graph_product edge lists must be tuples")
        return GraphProductTopology(product_type, n1, n2, edges1, edges2)
    if topology_id == "half_hypercube":
        if not isinstance(n, int) or n < 2:
            raise ValueError("half_hypercube requires integer parameter n >= 2")
        return HalfHypercubeTopology(n=n)
    if topology_id == "hierarchical_cubic_network":
        if not isinstance(n, int) or n < 1:
            raise ValueError("hierarchical_cubic_network requires positive integer parameter n")
        return HierarchicalCubicNetworkTopology(n=n)
    if topology_id == "hierarchical_folded_cube":
        if not isinstance(n, int) or n < 2:
            raise ValueError("hierarchical_folded_cube requires integer parameter n >= 2")
        return HierarchicalFoldedCubeTopology(n=n)
    if topology_id == "hierarchical_pancake_network":
        if not isinstance(n, int) or n < 2 or n > 4:
            raise ValueError("hierarchical_pancake_network requires integer parameter 2 <= n <= 4")
        return HierarchicalPancakeNetworkTopology(n=n)
    if topology_id == "hierarchical_burnt_pancake_network":
        if not isinstance(n, int) or n < 1 or n > 3:
            raise ValueError(
                "hierarchical_burnt_pancake_network requires integer parameter 1 <= n <= 3"
            )
        return HierarchicalBurntPancakeNetworkTopology(n=n)
    if topology_id == "dual_cube":
        if not isinstance(n, int) or n < 2 or n > 5:
            raise ValueError("dual_cube requires integer parameter 2 <= n <= 5")
        return DualCubeTopology(n=n)
    if topology_id == "hierarchical_star_network":
        if not isinstance(n, int) or n < 2 or n > 4:
            raise ValueError("hierarchical_star_network requires integer parameter 2 <= n <= 4")
        return HierarchicalStarNetworkTopology(n=n)
    if topology_id == "circulant_graph":
        jumps = parameters.get("jumps", (1,))
        if not isinstance(n, int) or n < 3 or not isinstance(jumps, tuple):
            raise ValueError("circulant_graph requires integer n >= 3 and tuple jumps")
        return CirculantGraphTopology(n=n, jumps=jumps)
    if topology_id == "wheel_network":
        if not isinstance(n, int) or n < 3 or n > 9:
            raise ValueError("wheel_network requires integer parameter 3 <= n <= 9")
        return WheelTopology(n=n)
    if topology_id == "star_graph":
        if not isinstance(n, int) or n < 2 or n > 9:
            raise ValueError("star_graph requires integer parameter 2 <= n <= 9")
        return StarGraphTopology(n=n)
    if topology_id == "arrangement_graph":
        k = parameters.get("k")
        if not isinstance(n, int) or not isinstance(k, int) or not (1 <= k <= n <= 9):
            raise ValueError("arrangement_graph requires integer parameters 1 <= k <= n <= 9")
        return ArrangementGraphTopology(n=n, k=k)
    if topology_id == "n_k_star_graph":
        k = parameters.get("k")
        if not isinstance(n, int) or not isinstance(k, int) or not (1 <= k <= n <= 9):
            raise ValueError("n_k_star_graph requires integer parameters 1 <= k <= n <= 9")
        return NKStarGraphTopology(n=n, k=k)
    if topology_id == "n_k_bubble_sort_network":
        k = parameters.get("k")
        if not isinstance(n, int) or not isinstance(k, int) or not (1 <= k <= n - 1 <= 8):
            raise ValueError("n_k_bubble_sort_network requires integers 1 <= k <= n - 1 and n <= 9")
        return NKBubbleSortNetworkTopology(n=n, k=k)
    if topology_id == "alternating_group_graph":
        if not isinstance(n, int) or n < 3 or n > 9:
            raise ValueError("alternating_group_graph requires integer parameter 3 <= n <= 9")
        return AlternatingGroupGraphTopology(n=n)
    if topology_id == "pancake_graph":
        if not isinstance(n, int) or n < 2 or n > 9:
            raise ValueError("pancake_graph requires integer parameter 2 <= n <= 9")
        return PancakeGraphTopology(n=n)
    if topology_id == "parity_cube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("parity_cube requires positive integer parameter n")
        return ParityCubeTopology(n=n)
    if topology_id == "q_plus_cayley_graph":
        q = parameters.get("q")
        if not isinstance(n, int) or not isinstance(q, int) or not (2 <= q <= n):
            raise ValueError("q_plus_cayley_graph requires integers 2 <= q <= n")
        return QPlusCayleyGraphTopology(n=n, q=q)
    if topology_id == "burnt_pancake_graph":
        if not isinstance(n, int) or n < 1 or n > 7:
            raise ValueError("burnt_pancake_graph requires integer parameter 1 <= n <= 7")
        return BurntPancakeGraphTopology(n=n)
    if topology_id == "bubble_sort_graph":
        if not isinstance(n, int) or n < 2 or n > 9:
            raise ValueError("bubble_sort_graph requires integer parameter 2 <= n <= 9")
        return BubbleSortGraphTopology(n=n)
    if topology_id == "bubble_sort_star_graph":
        if not isinstance(n, int) or n < 2 or n > 9:
            raise ValueError("bubble_sort_star_graph requires integer parameter 2 <= n <= 9")
        return BubbleSortStarGraphTopology(n=n)
    if topology_id == "balanced_hypercube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("balanced_hypercube requires positive integer parameter n")
        return BalancedHypercubeTopology(n=n)
    if topology_id == "crossed_cube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("crossed_cube requires positive integer parameter n")
        return CrossedCubeTopology(n=n)
    if topology_id == "bcdc_network":
        if not isinstance(n, int) or n < 2:
            raise ValueError("bcdc_network requires integer parameter n >= 2")
        return BCDCNetworkTopology(n=n)
    if topology_id == "bicube_network":
        if not isinstance(n, int) or n < 2:
            raise ValueError("bicube_network requires integer parameter n >= 2")
        return BicubeNetworkTopology(n=n)
    if topology_id == "complete_bipartite_graph":
        n1 = parameters.get("n1")
        n2 = parameters.get("n2")
        if not isinstance(n1, int) or not isinstance(n2, int) or not (1 <= n1 <= n2):
            raise ValueError("complete_bipartite_graph requires integers 1 <= n1 <= n2")
        return CompleteBipartiteGraphTopology(n1=n1, n2=n2)
    if topology_id == "data_center_network":
        m = parameters.get("m")
        if not isinstance(m, int) or m < 0 or not isinstance(n, int) or n < 2:
            raise ValueError("data_center_network requires integer parameters m >= 0 and n >= 2")
        return DataCenterNetworkTopology(m=m, n=n)
    if topology_id == "directed_k_ary_n_cube":
        k = parameters.get("k")
        if not isinstance(n, int) or n < 1 or not isinstance(k, int) or k < 2:
            raise ValueError("directed_k_ary_n_cube requires integer parameters n >= 1 and k >= 2")
        return DirectedKAryNCubeTopology(n=n, k=k)
    if topology_id == "divide_and_swap_cube":
        if not isinstance(n, int) or n < 2 or n & (n - 1) != 0:
            raise ValueError("divide_and_swap_cube requires parameter n = 2^d with d >= 1")
        return DivideAndSwapCubeTopology(n=n)
    if topology_id == "divide_and_swap_k_ary_n_cube":
        k = parameters.get("k")
        if (
            not isinstance(n, int)
            or n < 1
            or n & (n - 1) != 0
            or not isinstance(k, int)
            or k < 4
            or k % 2 != 0
        ):
            raise ValueError(
                "divide_and_swap_k_ary_n_cube requires n = 2^d and even integer k >= 4"
            )
        return DivideAndSwapKAryNCubeTopology(n=n, k=k)
    if topology_id == "exchanged_hypercube":
        s = parameters.get("s")
        t = parameters.get("t")
        if not isinstance(s, int) or not isinstance(t, int) or not (1 <= s <= t) or s + t > 8:
            raise ValueError("exchanged_hypercube requires integers 1 <= s <= t with s + t <= 8")
        return ExchangedHypercubeTopology(s=s, t=t)
    if topology_id == "folded_divide_and_swap_cube":
        if not isinstance(n, int) or n < 2 or n & (n - 1) != 0:
            raise ValueError("folded_divide_and_swap_cube requires parameter n = 2^d with d >= 1")
        return FoldedDivideAndSwapCubeTopology(n=n)
    if topology_id == "folded_locally_twisted_cube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("folded_locally_twisted_cube requires positive integer parameter n")
        return FoldedLocallyTwistedCubeTopology(n=n)
    if topology_id == "fixed_z_cube":
        k = parameters.get("k")
        if not isinstance(n, int) or n < 1 or not isinstance(k, int) or k < 0:
            raise ValueError("fixed_z_cube requires integers n >= 1 and k >= 0")
        return FixedZCubeTopology(n=n, k=k)
    if topology_id == "fully_connected_cubic_network":
        if not isinstance(n, int) or n < 1:
            raise ValueError("fully_connected_cubic_network requires positive integer parameter n")
        return FullyConnectedCubicNetworkTopology(n=n)
    if topology_id == "hypercube_like_network":
        if not isinstance(n, int) or n < 0:
            raise ValueError("hypercube_like_network requires integer parameter n >= 0")
        matching = parameters.get("matching", ())
        if not isinstance(matching, tuple):
            raise ValueError("hypercube_like_network matching must be a tuple")
        seed = parameters.get("seed", 0)
        if not isinstance(seed, int):
            raise ValueError("hypercube_like_network seed must be an integer")
        return HypercubeLikeNetworkTopology(n=n, matching=matching, seed=seed)
    if topology_id == "locally_twisted_cube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("locally_twisted_cube requires positive integer parameter n")
        return LocallyTwistedCubeTopology(n=n)
    if topology_id == "mobius_cube":
        variant = parameters.get("variant", "0")
        if isinstance(variant, int):
            variant = str(variant)
        if variant not in {"0", "1"}:
            raise ValueError('mobius_cube variant must be "0" or "1"')
        if not isinstance(n, int) or n < 1:
            raise ValueError("mobius_cube requires positive integer parameter n")
        return MobiusCubeTopology(n=n, variant=variant)
    if topology_id == "modified_bubble_sort_graph":
        if not isinstance(n, int) or n < 2:
            raise ValueError("modified_bubble_sort_graph requires integer parameter n >= 2")
        return ModifiedBubbleSortGraphTopology(n=n)
    if topology_id == "split_star_network":
        if not isinstance(n, int) or n < 2:
            raise ValueError("split_star_network requires integer parameter n >= 2")
        return SplitStarNetworkTopology(n=n)
    if topology_id == "spined_cube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("spined_cube requires positive integer parameter n")
        return SpinedCubeTopology(n=n)
    if topology_id == "strong_exchanged_hypercube":
        s = parameters.get("s")
        t = parameters.get("t")
        if not isinstance(s, int) or not isinstance(t, int) or s < 1 or t < 1:
            raise ValueError("strong_exchanged_hypercube requires integer parameters s >= 1 and t >= 1")
        return StrongExchangedHypercubeTopology(s=s, t=t)
    if topology_id == "twisted_hypercube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("twisted_hypercube requires positive integer parameter n")
        return TwistedHypercubeTopology(n=n)
    if topology_id == "varietal_hypercube":
        if not isinstance(n, int) or n < 1:
            raise ValueError("varietal_hypercube requires positive integer parameter n")
        return VarietalHypercubeTopology(n=n)
    if topology_id == "transposition_tree_cayley_graph":
        tree_edges = parameters.get("tree_edges")
        if not isinstance(n, int) or n < 2 or n > 9 or not isinstance(tree_edges, tuple):
            raise ValueError(
                "transposition_tree_cayley_graph requires 2 <= n <= 9 and tuple tree_edges"
            )
        if not all(isinstance(edge, tuple) and len(edge) == 2 for edge in tree_edges):
            raise ValueError("tree_edges must be a tuple of integer pairs")
        return TranspositionTreeCayleyGraphTopology(n=n, tree_edges=tree_edges)
    if topology_id == "torus_network":
        m = parameters.get("m")
        if not isinstance(m, int) or not isinstance(n, int) or m < 3 or n < 3:
            raise ValueError("torus_network requires integer parameters m,n >= 3")
        return TorusNetworkTopology(m=m, n=n)
    if topology_id == "wk_recursive_network":
        d = parameters.get("d")
        t = parameters.get("t")
        if not isinstance(d, int) or not isinstance(t, int) or d < 2 or t < 0:
            raise ValueError("wk_recursive_network requires integer parameters d >= 2 and t >= 0")
        return WKRecursiveNetworkTopology(d=d, t=t)
    raise ValueError(f"unknown topology: {topology_id}")


def get_structure(structure_id: str, **parameters: object) -> Structure:
    if structure_id == "K_1":
        return SingleVertexStructure()
    if structure_id == "K_1,m":
        leaves = parameters.get("m")
        if not isinstance(leaves, int) or leaves < 1:
            raise ValueError("K_1,m requires positive integer parameter m")
        return StarStructure(leaves)
    if structure_id == "P_l":
        order = parameters.get("l")
        if not isinstance(order, int) or order < 1:
            raise ValueError("P_l requires positive integer parameter l")
        return PathStructure(order)
    if structure_id == "C_l":
        length = parameters.get("l")
        if not isinstance(length, int) or length < 3:
            raise ValueError("C_l requires integer parameter l >= 3")
        return CycleStructure(length)
    if structure_id == "K_m":
        order = parameters.get("m")
        if not isinstance(order, int) or order < 1:
            raise ValueError("K_m requires positive integer parameter m")
        return CliqueStructure(order)
    if structure_id == "T_l":
        leaves = parameters.get("l")
        if not isinstance(leaves, int) or leaves < 1:
            raise ValueError("T_l requires positive integer parameter l")
        return TwoStepStarStructure(leaves)
    if structure_id == "connected_graph_H":
        return ConnectedGraphHStructure()
    if structure_id == "directed_path":
        order = parameters.get("l")
        if not isinstance(order, int) or order < 1:
            raise ValueError("directed_path requires positive integer parameter l")
        return DirectedPathStructure(order)
    if structure_id == "directed_cycle":
        length = parameters.get("l")
        if not isinstance(length, int) or length < 3:
            raise ValueError("directed_cycle requires integer parameter l >= 3")
        return DirectedCycleStructure(length)
    if structure_id == "directed_in_star":
        leaves = parameters.get("t")
        if not isinstance(leaves, int) or leaves < 1:
            raise ValueError("directed_in_star requires positive integer parameter t")
        return DirectedInStarStructure(leaves)
    if structure_id.startswith("K_1,"):
        leaves = int(structure_id.split(",", 1)[1])
        return StarStructure(leaves)
    if structure_id.startswith("P") and structure_id[1:].isdigit():
        return PathStructure(int(structure_id[1:]))
    if structure_id.startswith("C") and structure_id[1:].isdigit():
        return CycleStructure(int(structure_id[1:]))
    if structure_id.startswith("K_") and structure_id[2:].isdigit():
        return CliqueStructure(int(structure_id[2:]))
    raise ValueError(f"unknown structure: {structure_id}")
