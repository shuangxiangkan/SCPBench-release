# SCPBench

SCPBench is a benchmark built from the literature on structure connectivity.
It collects the published exact formulas, normalizes each of them into a
record, and connects every record to executable network generators and an
exact solver for small instances.

| | |
| --- | ---: |
| Source papers | 58 |
| Theorem records | 293 |
| Records on structure / substructure connectivity | 171 / 122 |
| Executable network families / pattern families | 50 / 9 |
| Records with exact values of small instances | 207 |
| Exact finite instances | 564 |

The literature snapshot is current through December 13, 2026. The source
papers are listed at the end of this file.

## Layout

```text
SCPBench/
  theorems/<network>/<pattern>.<type>.json     theorem records
  theorems/<network>/<pattern>.*validation.json exact values of small instances
  definitions/topologies/                      definitions of the network families
  definitions/structures/                      definitions of the fault patterns
  data/theorems.json                           index of all records
  tools/scpbench/                              generators, enumerators and the solver
  tools/*.py                                   command-line tools
  tools/tests/                                 unit tests
  scripts/                                     index, consistency check, recomputation
```

## Theorem records

`theorems/<network>/<pattern>.<type>.json` holds one record, where `<type>` is
`structure` or `substructure`. A record states what the source paper states:

- `graph_family`, `fault_structure`, `connectivity_type`: the network family,
  the fault pattern and the parameter that is determined;
- `statement.value` and `statement.conditions`: the formula and the range of
  parameters for which it is stated;
- `source`: the paper and the number of the theorem in it;
- `topology_definition`, `structure_definition`: the executable definitions;
- `finite_validation`: the file with exact values of small instances, if any.

Of the 293 records, 283 have the status `published` and carry an exact
formula. The other 10 have the status `catalog_stub`: the source discusses the
network and the pattern but gives a bound or leaves the value open.

A record preserves the statement of its source. It is not a proof, and
agreement on small instances does not establish a formula.

## Exact values of small instances

For 207 records the exact solver has been run on the instances of the stated
range that are small enough for exhaustive search. The 564 results are stored
next to the records:

```text
<pattern>.structure.json    -> <pattern>.finite_validation.json
<pattern>.substructure.json -> <pattern>.substructure_validation.json
```

Every instance lists the parameters, the number of copies of the pattern, the
number of sets examined, the exact value, the value of the published formula
and one minimum cut. For the other 86 records this release contains no exact
value; in most cases the smallest network of the stated range is beyond
exhaustive search.

Two records carry the field `boundary_case`: the exact value of the smallest
network of their stated range differs from the published formula. They are
described in `../boundary-cases/`.

## Conventions

The generators, the enumerators and the solver share the following
conventions.

1. A copy of `H` is a subgraph isomorphic to `H`; it need not be induced.
2. The copies of a cut may overlap.
3. Removing a cut deletes the union of the vertex sets of its members.
4. A cut leaves a disconnected graph or a single vertex. A set that contains
   every vertex is not a cut.
5. For a directed network the orientation of the pattern is preserved, and the
   remaining digraph is tested for strong connectivity.
6. For substructure connectivity each member may be a copy of any connected
   subgraph of `H`.

## Exact solver

The solver enumerates all copies of the pattern in the network and examines
the sets of copies in order of increasing size; the first set that is a cut
gives the exact value.

```bash
# kappa(Q_4; K_{1,2})
python3 SCPBench/tools/exact_structure_connectivity.py \
    --topology hypercube --n 4 --structure K_1,m --structure-param m=2

# kappa_s(Q_4; K_{1,2})
python3 SCPBench/tools/exact_structure_connectivity.py \
    --topology hypercube --n 4 --structure K_1,m --structure-param m=2 \
    --connectivity-type substructure

# values for a range of small dimensions
python3 SCPBench/tools/small_graph_sweep.py --help

# check a given cut
python3 SCPBench/tools/verify_certificate.py --help
```

The identifiers of the networks and patterns are the file names under
`definitions/`. Besides the 50 network families of the theorem records, the
definitions include the spined cube, the varietal hypercube, the Z-cube and
the parity cube, which are the networks of `../new-results/`.

## Scripts

```bash
python3 SCPBench/scripts/build_index.py        # rebuild data/theorems.json
python3 SCPBench/scripts/check_benchmark.py    # consistency check
python3 SCPBench/scripts/recheck_instances.py  # recompute stored exact values
```

## Source papers

The theorem records are transcribed from the following 58 papers.

1. Extra Connectivity and Structure Connectivity of 2-Dimensional Torus Networks. International Journal of Foundations of Computer Science 33(2) (2022) 155-173.
2. Hyper star fault tolerance of bubble sort networks. Theoretical Computer Science 951 (2023) 113770.
3. Hyper Star Fault Tolerance of Hierarchical Star Networks. Journal of Interconnection Networks 23(4) (2023) 2350001.
4. Hyper star structure connectivity of hierarchical folded cubic networks. The Journal of Supercomputing 80 (2024) 14224-14241.
5. Hyper star structure connectivity of hierarchical pancake networks. The Journal of Supercomputing 82, Article 426 (2026).
6. Hyper star structure fault tolerance of half hypercube. The Journal of Supercomputing 80 (2024) 23609-23627.
7. K_{1,r}-structure connectivity and neighbor connectivity in hierarchical networks. Journal of Combinatorial Optimization 52 (2026) 25.
8. On the super substructure connectivity of pancake graphs. Journal of Applied Mathematics and Computing 72 (2026) 242.
9. P_k and C_k structure and substructure connectivity of hypercubes. arXiv:2002.10134v1 [math.CO] (2020).
10. Path and cycle fault tolerance of bubble-sort graph networks. Theoretical Computer Science 779 (2019) 8-16.
11. Reliability evaluation of Modified bubble-sort graph networks based on structure fault pattern. Applied Mathematics and Computation 430 (2022) 127257.
12. Star and h-step-limited star connectivity of exchanged hypercubes. Information and Computation 311 (2026) 105478.
13. Star structure connectivities of pancake graphs and burnt pancake graphs. International Journal of Parallel, Emergent and Distributed Systems 36(5) (2021) 440-448.
14. Star structure connectivity of Cayley graphs generated by transposition trees. The Journal of Supercomputing 79 (2023) 4398-4411.
15. Star Structure Connectivity of Folded hypercubes and Augmented cubes. arXiv:2111.10514v2 [math.CO] (2022).
16. Star structure fault tolerance of Bicube networks. International Journal of Computer Mathematics: Computer Systems Theory 9(1) (2024) 21-32.
17. Structure and substructure connectivity of alternating group graphs. Applied Mathematics and Computation 391 (2021) 125639.
18. Structure and substructure connectivity of balanced hypercubes. arXiv:1808.02375v1 [math.CO] (2018).
19. Structure and substructure connectivity of circulant graphs and hypercubes. Arab Journal of Mathematical Sciences 27(1) (2021).
20. Structure and substructure connectivity of divide-and-swap cube. Theoretical Computer Science 880 (2021) 20-36.
21. Structure and substructure connectivity of folded divide-and-swap cube. The Journal of Supercomputing 81:600 (2025).
22. Structure and Substructure Connectivity of Hypercube-Like Networks. Parallel Processing Letters 30(3) (2020) 2040007.
23. Structure connectivity and substructure connectivity of (n, k)-star graph networks. 2018 15th International Symposium on Pervasive Systems, Algorithms and Networks (I-SPAN), IEEE, pp. 240-246.
24. Structure Connectivity and Substructure Connectivity of Alternating Group Graphs. IEEE conference paper (2018), pp. 317-321, ISBN 978-1-5386-7672-1.
25. Structure connectivity and substructure connectivity of bubble-sort star graph networks. Applied Mathematics and Computation 363 (2019) 124632.
26. Structure connectivity and substructure connectivity of hypercubes. Theoretical Computer Science 634 (2016) 97-107.
27. Structure connectivity and substructure connectivity of k-ary n-cube networks. Information Sciences 433-434 (2018) 115-124.
28. Structure connectivity and substructure connectivity of Möbius cubes. The Computer Journal 67(12) (2024) 3207-3220.
29. Structure connectivity and substructure connectivity of split-star networks. Discrete Applied Mathematics 341 (2023) 359-371.
30. Structure connectivity and substructure connectivity of star graphs. Discrete Applied Mathematics 284 (2020) 472-480.
31. Structure connectivity and substructure connectivity of strong exchanged hypercube. Theoretical Computer Science 1069 (2026) 115801.
32. Structure connectivity and substructure connectivity of the crossed cube. Theoretical Computer Science 824-825 (2020) 67-80.
33. Structure connectivity and substructure connectivity of the directed k-ary n-cube. International Journal of Parallel, Emergent and Distributed Systems 37(6) (2022) 649-658.
34. Structure connectivity and substructure connectivity of twisted hypercubes. arXiv:1803.08408v1 [math.CO] (2018).
35. Structure connectivity and substructure connectivity of wheel networks. Theoretical Computer Science (2020).
36. Structure connectivity of a class of Cayley graph. International Journal of Computer Mathematics: Computer Systems Theory 10(1-2) (2025) 1-12.
37. Structure connectivity of folded cross cubes. The Computer Journal 68(5) (2025) 502-509.
38. Structure connectivity of folded crossed cubes based on faulty stars. Journal of Applied Mathematics and Computing (2025).
39. Structure connectivity of folded locally twisted cubes. International Journal of Computer Mathematics: Computer Systems Theory 10(1-2) (2025) 32-43.
40. Structure fault tolerance of balanced hypercubes. Theoretical Computer Science 845 (2020) 198-207.
41. Structure Fault Tolerance of Bubble-Sort Star Graphs. Information 14(2) (2023) 120.
42. Structure Fault Tolerance of Exchanged Hypercube. The Computer Journal 67(2) (2024) 527-536.
43. Structure Fault Tolerance of Fully Connected Cubic Networks. Mathematics 13(9) (2025) 1532.
44. Structure fault tolerance of hypercubes and folded hypercubes. Theoretical Computer Science 711 (2018) 44-55.
45. Structure fault tolerance of k-ary n-cube networks. Theoretical Computer Science 795 (2019) 213-218.
46. Structure fault tolerance of WK-recursive networks. Theoretical Computer Science 910 (2022) 113-120.
47. Structure Fault-tolerance of Arrangement Graphs. Applied Mathematics and Computation 381 (2020) 125287.
48. Structure fault-tolerance of divide-and-swap k-ary n-cube. Theoretical Computer Science 947 (2023) 113704.
49. Structure Fault-tolerance of the Augmented Cube. Journal of Internet Technology 21(6) (2020) 1733-1746.
50. Super fault-tolerance assessment of locally twisted cubes based on the structure connectivity. Theoretical Computer Science 889 (2021) 25-40.
51. The (strong) structure connectivity and (strong) substructure connectivity of the (n, k)-bubble-sort network. Applied Mathematics and Computation 425 (2022) 127078.
52. The cycle-structure connectivity of crossed cubes. Theoretical Computer Science 922 (2022) 335-345.
53. The Path-Structure Connectivity of Augmented k-ary n-cubes. The Computer Journal 66(12) (2023) 3119-3130.
54. The star-structure connectivity and star-substructure connectivity of hypercubes and folded hypercubes. The Computer Journal 65 (2022) 3156-3166; arXiv:2009.13751.
55. The structure connectivity of Data Center Networks. arXiv:2212.13003 (2022).
56. The Structure connectivity of Enhanced Hypercube Networks. Journal of Combinatorial Mathematics and Combinatorial Computing 110 (2019) 171-180.
57. The structure fault tolerance of burnt pancake networks. Open Mathematics (2023), doi:10.1515/math-2023-0113.
58. The structure fault-tolerability analysis of product graphs. Journal of the Chinese Institute of Engineers (2026).
