import Prover.Contracts.RecursiveTopology

open Set
open scoped SimpleGraph

namespace TopoProof

universe u v

/--
The structure-facing part of a separator lower bound.

`deletionFactor` bounds the number of removed vertices per copy.
`boundaryCapacity` bounds how many neighbors of one isolated survivor a
single copy can cover.
-/
structure StructureCapacityContract
    {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) where
  deletionFactor : ℕ
  boundaryCapacity : ℕ
  removedCardBound :
    ∀ F : StructureFamily G H,
      F.removedVertices.Finite ∧
        F.removedVertices.ncard ≤ deletionFactor * F.size
  removedNeighborsBoundary :
    ∀ (F : StructureFamily G H) (x : V),
      (∀ y, G.Adj x y → y ∈ F.removedVertices) →
      (G.neighborSet x).ncard ≤ boundaryCapacity * F.size

/--
Combine a topology separator contract and a structure capacity contract into
a complete structure-connectivity lower-bound certificate.

The two arithmetic hypotheses are deliberately explicit: they are the only
target-formula-specific part of this assembly step.
-/
noncomputable def assembleStructureSeparatorBoundaryCertificate
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (topology : TopologySeparatorContract G)
    (capacity : StructureCapacityContract G H)
    (target : ℕ)
    (belowTargetFits :
      ∀ m, m < target →
        capacity.deletionFactor * m <
          topology.separatorThreshold)
    (capacityImpliesTarget :
      ∀ m, topology.neighborCount ≤
          capacity.boundaryCapacity * m →
        target ≤ m) :
    StructureSeparatorBoundaryCertificate G H target := by
  have hisolated :
      ∀ (F : StructureFamily G H) (x : V),
        x ∈ F.remainingVertices →
        (∀ y, G.Adj x y → y ∈ F.removedVertices) →
        target ≤ F.size := by
    intro F x _hxRemaining hremoved
    apply capacityImpliesTarget F.size
    rw [← topology.neighborCount_eq x]
    exact capacity.removedNeighborsBoundary F x hremoved
  exact
    { deletionFactor := capacity.deletionFactor
      separatorThreshold := topology.separatorThreshold
      removedCardBound := capacity.removedCardBound
      belowTargetFits := belowTargetFits
      separatorProfile := topology.separatorProfile
      isolatedBoundary := hisolated
      subsingletonBoundary :=
        StructureSeparatorBoundaryCertificate.subsingletonBoundary_of_isolatedBoundary
          hisolated }

end TopoProof
