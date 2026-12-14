import Prover.Contracts.RecursiveTopology
import Prover.Topologies.PaperTwistedHypercube
import Prover.Topologies.TwistedHypercubeConnectivity

open Set
open scoped SimpleGraph

namespace TopoProof

/--
Every valid twist schedule supplies the same recursive-topology contract.
Consequently, downstream lower-bound assembly is independent of the
schedule's concrete coordinate formula.
-/
noncomputable def twistedHypercubeRecursiveTopologyContract
    (schedule : TwistSchedule) :
    RecursiveTopologyContract
      HypercubeVertex (twistedHypercube schedule) := by
  classical
  refine
    { neighborCount := fun n => n
      smallDeletionThreshold := fun n => n
      separatorThreshold := fun n => 2 * n - 2
      separatorMinDimension := 2
      cross := scheduledTwistEquiv schedule
      recursiveIso := twistedHypercubeRecursiveIso schedule
      neighborCount_eq := ?_
      connectedAfterSmallDeletion :=
        twistedHypercube_connected_after_small_deletion schedule
      separatorProfile := ?_ }
  · intro n x
    rw [← Set.fintypeCard_eq_ncard]
    rw [SimpleGraph.card_neighborSet_eq_degree]
    exact twistedHypercube_degree schedule n x
  · intro n hn
    exact
      { classify := fun R _hfinite hsmall =>
          twistedHypercube_connected_or_exists_isolated_after_few_deletions
            schedule hn R hsmall }

/-- The paper's logarithmic twist schedule as one concrete contract instance. -/
noncomputable def paperTwistedHypercubeRecursiveTopologyContract :
    RecursiveTopologyContract
      HypercubeVertex paperTwistedHypercube := by
  change
    RecursiveTopologyContract HypercubeVertex
      (twistedHypercube paperTwistSchedule)
  exact twistedHypercubeRecursiveTopologyContract paperTwistSchedule

end TopoProof
