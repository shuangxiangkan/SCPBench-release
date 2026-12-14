import Prover.Certificates.EdgeStarCapacity
import Prover.Connectivity.Basic
import Prover.Topologies.TwistedHypercubeContract

open Set
open scoped SimpleGraph

namespace TopoProof

/-- Local edge capacity for any twist-schedule cube. -/
noncomputable def twistedHypercubeK11_structureCapacityContract
    (schedule : TwistSchedule) (n : ℕ) :
    StructureCapacityContract
      (twistedHypercube schedule n) (star 1) :=
  starOneStructureCapacityContract
    (twistedHypercube schedule n)
    (twistedHypercube_neighbors_not_adj schedule n)

/-- Generic `n - 1` edge-structure lower-bound certificate. -/
noncomputable def twistedHypercubeK11_separatorBoundaryCertificate
    (schedule : TwistSchedule) (n : ℕ) (hn : 3 ≤ n) :
    StructureSeparatorBoundaryCertificate
      (twistedHypercube schedule n) (star 1) (n - 1) := by
  let topology :=
    (twistedHypercubeRecursiveTopologyContract schedule).separatorAt
      n (by
        change 2 ≤ n
        omega)
  let capacity :=
    twistedHypercubeK11_structureCapacityContract schedule n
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
theorem twistedHypercubeK11_every_cut_lower
    (schedule : TwistSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ F : StructureFamily
          (twistedHypercube schedule n) (star 1),
        F.IsCut → n - 1 ≤ F.size := by
  intro n hn
  exact
    (twistedHypercubeK11_separatorBoundaryCertificate
      schedule n hn).everyCut

/-- Checked class-level `K_{1,1}` lower bound. -/
theorem twistedHypercubeK11_structureConnectivity_lower
    (schedule : TwistSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      (((n - 1 : ℕ) : ℕ∞)) ≤
        structureConnectivity
          (twistedHypercube schedule n) (star 1) := by
  intro n hn
  exact
    le_structureConnectivity
      (n - 1)
      (twistedHypercubeK11_every_cut_lower schedule n hn)

end TopoProof
