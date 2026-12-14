import Prover.Constructions.SpinedCubeStar
import Prover.Constructions.VarietalHypercubeStar
import Prover.Constructions.FixedZCubeStar
import Prover.Constructions.VarietalHypercubeEdge
import Prover.Constructions.FixedZCubeEdge
import Prover.Constructions.SpinedCubeEdge

/-!
# The six new results

Each statement below is one of the six new results on structure connectivity.
`star m` is the pattern `K_{1,m}`, and `(n + 1) / 2` is the integer division
that equals `⌈n/2⌉`.
-/

namespace TopoProof

/-- Result 1: `κ(SQ_n; K_{1,2}) = ⌈n/2⌉` for `n ≥ 3`. -/
theorem newResult1 :
    ∀ n : ℕ, 3 ≤ n →
      structureConnectivity (spinedCube n) (star 2) = (((n + 1) / 2 : ℕ) : ℕ∞) :=
  spinedCubeK12_structureConnectivity

/-- Result 2: `κ(VQ_n; K_{1,2}) = ⌈n/2⌉` for `n ≥ 3`. -/
theorem newResult2 :
    ∀ n : ℕ, 3 ≤ n →
      structureConnectivity (varietalHypercube n) (star 2) = (((n + 1) / 2 : ℕ) : ℕ∞) :=
  varietalHypercubeK12_structureConnectivity

/-- Result 3: `κ(Z_{n,k}; K_{1,2}) = ⌈n/2⌉` for every `k` and `n ≥ 3`. -/
theorem newResult3 :
    ∀ k n : ℕ, 3 ≤ n →
      structureConnectivity (fixedZCube k n) (star 2) = (((n + 1) / 2 : ℕ) : ℕ∞) :=
  fixedZCubeK12_structureConnectivity

/-- Result 4: `κ(VQ_n; K_{1,1}) = n - 1` for `n ≥ 3`. -/
theorem newResult4 :
    ∀ n : ℕ, 3 ≤ n →
      structureConnectivity (varietalHypercube n) (star 1) = ((n - 1 : ℕ) : ℕ∞) :=
  varietalHypercubeK11_structureConnectivity

/-- Result 5: `κ(Z_{n,2}; K_{1,1}) = n - 1` for `n ≥ 3`. -/
theorem newResult5 :
    ∀ n : ℕ, 3 ≤ n →
      structureConnectivity (fixedZCube 2 n) (star 1) = ((n - 1 : ℕ) : ℕ∞) :=
  fixedZCubeK2K11_structureConnectivity

/-- Result 6: `κ(SQ_n; K_{1,1}) = n - 1` for `n = 3, 4` and `= n` for `n ≥ 5`. -/
theorem newResult6 :
    ∀ n : ℕ, 3 ≤ n →
      structureConnectivity (spinedCube n) (star 1) =
        if n ≤ 4 then ((n - 1 : ℕ) : ℕ∞) else (n : ℕ∞) :=
  spinedCubeK11_structureConnectivity

end TopoProof

#print axioms TopoProof.newResult1
#print axioms TopoProof.newResult2
#print axioms TopoProof.newResult3
#print axioms TopoProof.newResult4
#print axioms TopoProof.newResult5
#print axioms TopoProof.newResult6
