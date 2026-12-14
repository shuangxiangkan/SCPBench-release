import Prover.Certificates.SeparatorBoundary
import Prover.Topologies.RecursiveInterconnect

open Set
open scoped SimpleGraph

namespace TopoProof

universe u

/--
The topology-facing part of a separator lower bound.

It records only the number of neighbors that an isolated survivor exposes
and the small-deletion separator theorem. The certificate assembler does not
need to know how the topology was constructed.
-/
structure TopologySeparatorContract
    {V : Type u} (G : SimpleGraph V) where
  neighborCount : ℕ
  separatorThreshold : ℕ
  neighborCount_eq :
    ∀ x : V, (G.neighborSet x).ncard = neighborCount
  separatorProfile :
    ConnectedOrIsolatedProfile G separatorThreshold

/--
Reusable interface for binary, two-copy recursive topology families.

The metric functions are supplied by each graph family instead of being
fixed to hypercube formulas. The recursive isomorphism records construction;
the deletion fields record the global consequences consumed downstream.
-/
structure RecursiveTopologyContract
    (Vertex : ℕ → Type u)
    (G : (n : ℕ) → SimpleGraph (Vertex n)) where
  neighborCount : ℕ → ℕ
  smallDeletionThreshold : ℕ → ℕ
  separatorThreshold : ℕ → ℕ
  separatorMinDimension : ℕ
  cross :
    (n : ℕ) → Vertex n ≃ Vertex n
  recursiveIso :
    ∀ n,
      G (n + 1) ≃g recursiveInterconnect (G n) (cross n)
  neighborCount_eq :
    ∀ (n : ℕ) (x : Vertex n),
      ((G n).neighborSet x).ncard = neighborCount n
  connectedAfterSmallDeletion :
    ∀ (n : ℕ) (R : Set (Vertex n)),
      R.ncard < smallDeletionThreshold n →
        (SimpleGraph.induce Rᶜ (G n)).Connected
  separatorProfile :
    ∀ (n : ℕ), separatorMinDimension ≤ n →
      ConnectedOrIsolatedProfile (G n) (separatorThreshold n)

namespace RecursiveTopologyContract

/--
Project a recursive topology contract to the dimension-specific interface
consumed by the generic separator-boundary certificate assembler.
-/
def separatorAt
    {Vertex : ℕ → Type u}
    {G : (n : ℕ) → SimpleGraph (Vertex n)}
    (C : RecursiveTopologyContract Vertex G)
    (n : ℕ) (hn : C.separatorMinDimension ≤ n) :
    TopologySeparatorContract (G n) where
  neighborCount := C.neighborCount n
  separatorThreshold := C.separatorThreshold n
  neighborCount_eq := C.neighborCount_eq n
  separatorProfile := C.separatorProfile n hn

end RecursiveTopologyContract

end TopoProof
