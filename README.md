# SCPBench, two boundary cases and six new results on structure connectivity

This repository accompanies the paper *From Small Instances to Verified
Theorems: LLM-Guided Structure Fault-Tolerance Analysis of Interconnection
Networks*. It contains the data and the results of the paper:

| Folder | Content |
| --- | --- |
| `SCPBench/` | The benchmark: 293 published theorems on structure and substructure connectivity from 58 papers, executable definitions of the networks and fault patterns, an exact solver, and the exact values of 564 small instances. |
| `boundary-cases/` | The two boundary cases in which a published formula and the exact value differ, with the output of the exact solver and an independent check. |
| `new-results/` | The six new results on the structure connectivity of spined cubes, varietal hypercubes and Z-cubes, with their proofs checked by Lean. |

The repository contains results only. The implementation of TopoProof is not
part of it.

## Structure connectivity

Let `G` be a connected graph and `H` a connected fault pattern. A set of
subgraphs of `G`, each isomorphic to `H`, is an *H-structure cut* if deleting
all their vertices leaves `G` disconnected or with a single vertex. The
*H-structure connectivity* `kappa(G; H)` is the minimum size of such a set.
*Substructure connectivity* `kappa_s(G; H)` allows every member to be
isomorphic to a connected subgraph of `H`. The members may overlap and need
not be induced subgraphs.

## Quick check

Python 3.10 or later is required; the benchmark has no other dependency
(one test file uses `networkx` and is skipped when it is not installed).

```bash
# consistency of the benchmark data
python3 SCPBench/scripts/check_benchmark.py

# unit tests of the network generators and the solver
python3 -m unittest discover -s SCPBench/tools/tests -p 'test_*.py'

# an exact value: kappa(Q_3; K_{1,2}) = 2
python3 SCPBench/tools/exact_structure_connectivity.py \
    --topology hypercube --n 3 --structure K_1,m --structure-param m=2

# recompute the stored exact values of one record
python3 SCPBench/scripts/recheck_instances.py --group hypercube-k12-structure

# the two boundary cases, checked without any SCPBench code
python3 boundary-cases/independent_check.py
```

The Lean proofs are checked with Lean 4.32.0 and Mathlib:

```bash
cd new-results/lean
lake exe cache get
lake build
```

## License

Code (Python and Lean) is released under the MIT License, and the benchmark
data and documentation under CC BY 4.0; see `LICENSE`. The source papers are
not part of this repository.
