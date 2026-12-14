import Prover.Contracts.RecursiveTopology
import Prover.Topologies.MatchingScheduleCubeConnectivity

open Set
open scoped SimpleGraph

namespace TopoProof

/--
Every zero-anchored perfect-matching schedule supplies the same recursive
separator contract. The concrete coordinate formula is irrelevant.
-/
noncomputable def matchingScheduleCubeRecursiveTopologyContract
    (schedule : MatchingSchedule) :
    RecursiveTopologyContract
      HypercubeVertex (matchingScheduleCube schedule) := by
  classical
  refine
    { neighborCount := fun n => n
      smallDeletionThreshold := fun n => n
      separatorThreshold := fun n => 2 * n - 2
      separatorMinDimension := 2
      cross := matchingScheduleEquiv schedule
      recursiveIso := matchingScheduleCubeRecursiveIso schedule
      neighborCount_eq := ?_
      connectedAfterSmallDeletion :=
        matchingScheduleCube_connected_after_small_deletion schedule
      separatorProfile := ?_ }
  · intro n x
    rw [← Set.fintypeCard_eq_ncard]
    rw [SimpleGraph.card_neighborSet_eq_degree]
    exact matchingScheduleCube_degree schedule n x
  · intro n hn
    exact
      { classify := fun R _hfinite hsmall =>
          matchingScheduleCube_connected_or_exists_isolated_after_few_deletions
            schedule hn R hsmall }

end TopoProof
