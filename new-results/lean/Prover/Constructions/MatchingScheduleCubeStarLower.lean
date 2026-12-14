import Prover.Certificates.TriangleFreeStarCapacity
import Prover.Connectivity.Basic
import Prover.Topologies.MatchingScheduleCubeContract

open Set
open scoped SimpleGraph

namespace TopoProof

/-- Local `K_{1,2}` boundary capacity for any matching-schedule cube. -/
noncomputable def matchingScheduleCubeK12_structureCapacityContract
    (schedule : MatchingSchedule) (n : ℕ) :
    StructureCapacityContract
      (matchingScheduleCube schedule n) (star 2) :=
  starTwoStructureCapacityContract
    (matchingScheduleCube schedule n)
    (matchingScheduleCube_neighbors_not_adj schedule n)

/--
The complete lower-bound certificate for any zero-anchored recursive
perfect-matching schedule.
-/
noncomputable def matchingScheduleCubeK12_separatorBoundaryCertificate
    (schedule : MatchingSchedule) (n : ℕ) (hn : 3 ≤ n) :
    StructureSeparatorBoundaryCertificate
      (matchingScheduleCube schedule n) (star 2) ((n + 1) / 2) := by
  let topology :=
    (matchingScheduleCubeRecursiveTopologyContract schedule).separatorAt
      n (by
        change 2 ≤ n
        omega)
  let capacity :=
    matchingScheduleCubeK12_structureCapacityContract schedule n
  refine
    assembleStructureSeparatorBoundaryCertificate
      topology capacity ((n + 1) / 2) ?_ ?_
  · intro m hm
    change 3 * m < 2 * n - 2
    omega
  · intro m hm
    change n ≤ 2 * m at hm
    omega

/-- Every legal `K_{1,2}` cut has at least `ceil(n/2)` members. -/
theorem matchingScheduleCubeK12_every_cut_lower
    (schedule : MatchingSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ F : StructureFamily
          (matchingScheduleCube schedule n) (star 2),
        F.IsCut → (n + 1) / 2 ≤ F.size := by
  intro n hn
  exact
    (matchingScheduleCubeK12_separatorBoundaryCertificate
      schedule n hn).everyCut

/-- Checked class-level lower bound. -/
theorem matchingScheduleCubeK12_structureConnectivity_lower
    (schedule : MatchingSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      (((n + 1) / 2 : ℕ) : ℕ∞) ≤
        structureConnectivity
          (matchingScheduleCube schedule n) (star 2) := by
  intro n hn
  exact
    le_structureConnectivity
      ((n + 1) / 2)
      (matchingScheduleCubeK12_every_cut_lower schedule n hn)

end TopoProof
