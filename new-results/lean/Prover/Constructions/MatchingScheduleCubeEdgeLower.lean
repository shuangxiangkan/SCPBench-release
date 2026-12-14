import Prover.Certificates.EdgeStarCapacity
import Prover.Connectivity.Basic
import Prover.Topologies.MatchingScheduleCubeContract

open Set
open scoped SimpleGraph

namespace TopoProof

/-- Local edge capacity for any matching-schedule cube. -/
noncomputable def matchingScheduleCubeK11_structureCapacityContract
    (schedule : MatchingSchedule) (n : ℕ) :
    StructureCapacityContract
      (matchingScheduleCube schedule n) (star 1) :=
  starOneStructureCapacityContract
    (matchingScheduleCube schedule n)
    (matchingScheduleCube_neighbors_not_adj schedule n)

/--
Every matching-schedule cube has `K_{1,1}` structure connectivity at least
`n - 1`. The bound uses only the recursive separator profile and local
triangle-freeness.
-/
noncomputable def matchingScheduleCubeK11_separatorBoundaryCertificate
    (schedule : MatchingSchedule) (n : ℕ) (hn : 3 ≤ n) :
    StructureSeparatorBoundaryCertificate
      (matchingScheduleCube schedule n) (star 1) (n - 1) := by
  let topology :=
    (matchingScheduleCubeRecursiveTopologyContract schedule).separatorAt
      n (by
        change 2 ≤ n
        omega)
  let capacity :=
    matchingScheduleCubeK11_structureCapacityContract schedule n
  refine
    assembleStructureSeparatorBoundaryCertificate
      topology capacity (n - 1) ?_ ?_
  · intro m hm
    change 2 * m < 2 * n - 2
    omega
  · intro m hm
    change n ≤ 1 * m at hm
    omega

/-- Every legal edge-structure cut has at least `n - 1` members. -/
theorem matchingScheduleCubeK11_every_cut_lower
    (schedule : MatchingSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ F : StructureFamily
          (matchingScheduleCube schedule n) (star 1),
        F.IsCut → n - 1 ≤ F.size := by
  intro n hn
  exact
    (matchingScheduleCubeK11_separatorBoundaryCertificate
      schedule n hn).everyCut

/-- Checked class-level `K_{1,1}` lower bound. -/
theorem matchingScheduleCubeK11_structureConnectivity_lower
    (schedule : MatchingSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      (((n - 1 : ℕ) : ℕ∞)) ≤
        structureConnectivity
          (matchingScheduleCube schedule n) (star 1) := by
  intro n hn
  exact
    le_structureConnectivity
      (n - 1)
      (matchingScheduleCubeK11_every_cut_lower schedule n hn)

end TopoProof
