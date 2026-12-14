# Six new results on structure connectivity

The six results below determine the structure connectivity of three
hypercube-like networks under the fault patterns `K_{1,1}` (a link) and
`K_{1,2}` (a node with two of its neighbours). All six are checked by Lean;
the proofs are in `lean/`.

| # | Network | Pattern | Result | Range |
| --- | --- | --- | --- | --- |
| 1 | Spined cube `SQ_n` | `K_{1,2}` | `kappa = ceil(n/2)` | `n >= 3` |
| 2 | Varietal hypercube `VQ_n` | `K_{1,2}` | `kappa = ceil(n/2)` | `n >= 3` |
| 3 | Z-cube `Z_{n,k}` | `K_{1,2}` | `kappa = ceil(n/2)` | `k >= 0`, `n >= 3` |
| 4 | Varietal hypercube `VQ_n` | `K_{1,1}` | `kappa = n - 1` | `n >= 3` |
| 5 | Z-cube `Z_{n,2}` | `K_{1,1}` | `kappa = n - 1` | `n >= 3` |
| 6 | Spined cube `SQ_n` | `K_{1,1}` | `kappa = n - 1` for `n = 3, 4`; `kappa = n` for `n >= 5` | `n >= 3` |

## The three networks

Each network is built recursively: the network of dimension `n` consists of
two copies of the network of dimension `n - 1`, and every node `0x` of the
first copy is joined to one node of the second copy. The network of dimension
1 is a single link.

- **Spined cube `SQ_n`.** The node `0 x_2 ... x_n` is joined to `1 x_2` for
  `n = 2`; to `1 (x_2 xor x_n) x_3 ... x_n` for `n = 3, 4`; and to
  `1 (x_2 xor x_{n-1}) (x_3 xor x_n) x_4 ... x_n` for `n >= 5`.
- **Varietal hypercube `VQ_n`.** If `n` is not divisible by 3, the node `0x` is
  joined to `1x`. If `n` is divisible by 3, the node `0abx` is joined to
  `1a(a xor b)x`.
- **Z-cube `Z_{n,k}`** with a fixed parameter `k >= 0`. The node `0x` is joined
  to `1 phi_k(x)`. For a string `x` of length `d`, `phi_k` is the identity when
  `d <= k`; it adds the last `d - k` bits to the first `d - k` bits when
  `k < d <= 2k`; and it adds the last `k` bits to the first `k` bits when
  `d >= 2k + 1`. Additions are modulo 2.

Executable definitions of the three networks are in
`../SCPBench/definitions/topologies/`, and the exact solver of SCPBench
computes the values of their small instances, for example

```bash
python3 SCPBench/tools/exact_structure_connectivity.py \
    --topology spined_cube --n 5 --structure K_1,m --structure-param m=1
```

## Lean theorems

| # | Theorem | File |
| --- | --- | --- |
| 1 | `TopoProof.spinedCubeK12_structureConnectivity` | `lean/Prover/Constructions/SpinedCubeStar.lean` |
| 2 | `TopoProof.varietalHypercubeK12_structureConnectivity` | `lean/Prover/Constructions/VarietalHypercubeStar.lean` |
| 3 | `TopoProof.fixedZCubeK12_structureConnectivity` | `lean/Prover/Constructions/FixedZCubeStar.lean` |
| 4 | `TopoProof.varietalHypercubeK11_structureConnectivity` | `lean/Prover/Constructions/VarietalHypercubeEdge.lean` |
| 5 | `TopoProof.fixedZCubeK2K11_structureConnectivity` | `lean/Prover/Constructions/FixedZCubeEdge.lean` |
| 6 | `TopoProof.spinedCubeK11_structureConnectivity` | `lean/Prover/Constructions/SpinedCubeEdge.lean` |

The six statements are collected in `lean/Prover/NewResults.lean`, which
restates each of them and proves it by the theorem above. For example, the
first result reads

```lean
theorem newResult1 :
    ∀ n : ℕ, 3 ≤ n →
      structureConnectivity (spinedCube n) (star 2) = (((n + 1) / 2 : ℕ) : ℕ∞)
```

where `(n + 1) / 2` is the integer division that equals `ceil(n/2)`,
`star m` is the pattern `K_{1,m}`, and the value is an extended natural number
because a network without a cut has structure connectivity infinity. The
definitions that the statements depend on are

| Notion | Definition | File |
| --- | --- | --- |
| Structure cut and structure connectivity | `StructureFamily`, `StructureFamily.IsCut`, `structureConnectivity` | `lean/Prover/Structure/Basic.lean` |
| The pattern `K_{1,m}` | `star` | `lean/Prover/Structures/Star.lean` |
| Spined cube | `spinedCube` | `lean/Prover/Topologies/SpinedCube.lean` |
| Varietal hypercube | `varietalHypercube` | `lean/Prover/Topologies/VarietalHypercube.lean` |
| Z-cube | `fixedZCube` | `lean/Prover/Topologies/FixedZCube.lean` |

## Checking the proofs

The proofs are written for Lean 4.32.0 with Mathlib; the versions are fixed in
`lean/lean-toolchain` and `lean/lake-manifest.json`.

```bash
cd new-results/lean
lake exe cache get     # download the compiled Mathlib
lake build             # check all files
```

The build succeeds without warnings about `sorry`. `lean/Prover/NewResults.lean`
ends with `#print axioms` for the six statements; they depend only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.
