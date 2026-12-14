import Prover.Structure.Basic

open Set
open scoped SimpleGraph

namespace TopoProof

universe u v

/--
A topology-level separator theorem reusable across many removed structures.

Below `threshold` deleted vertices, the surviving graph is connected or has
an isolated vertex. This is the `g = 1` extra-connectivity profile used by a
large class of structure-connectivity lower bounds.
-/
structure ConnectedOrIsolatedProfile
    {V : Type u} (G : SimpleGraph V) (threshold : ℕ) where
  classify :
    ∀ R : Set V, R.Finite → R.ncard < threshold →
      (SimpleGraph.induce Rᶜ G).Connected ∨
        ∃ x : ↥(Rᶜ), ∀ y : ↥(Rᶜ),
          ¬(SimpleGraph.induce Rᶜ G).Adj x y

/--
A lower-bound certificate for structure connectivity.

It separates the proof into four reusable facts: a deletion budget per copy,
a topology separator profile, a local capacity bound around an isolated
survivor, and the degenerate one-survivor case.
-/
structure StructureSeparatorBoundaryCertificate
    {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (target : ℕ) where
  deletionFactor : ℕ
  separatorThreshold : ℕ
  removedCardBound :
    ∀ F : StructureFamily G H,
      F.removedVertices.Finite ∧
        F.removedVertices.ncard ≤ deletionFactor * F.size
  belowTargetFits :
    ∀ m, m < target → deletionFactor * m < separatorThreshold
  separatorProfile :
    ConnectedOrIsolatedProfile G separatorThreshold
  isolatedBoundary :
    ∀ (F : StructureFamily G H) (x : V),
      x ∈ F.remainingVertices →
      (∀ y, G.Adj x y → y ∈ F.removedVertices) →
      target ≤ F.size
  subsingletonBoundary :
    ∀ F : StructureFamily G H,
      Nonempty F.RemainingVertex →
      Subsingleton F.RemainingVertex →
      target ≤ F.size

namespace StructureSeparatorBoundaryCertificate

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W} {target : ℕ}

/--
The one-survivor field follows from the isolated-survivor field in every
simple graph: if only one vertex remains, each of its neighbors was removed.
-/
theorem subsingletonBoundary_of_isolatedBoundary
    (hisolated :
      ∀ (F : StructureFamily G H) (x : V),
        x ∈ F.remainingVertices →
        (∀ y, G.Adj x y → y ∈ F.removedVertices) →
        target ≤ F.size) :
    ∀ F : StructureFamily G H,
      Nonempty F.RemainingVertex →
      Subsingleton F.RemainingVertex →
      target ≤ F.size := by
  intro F hnonempty hsubsingleton
  obtain ⟨x⟩ := hnonempty
  apply hisolated F x.1 x.2
  intro y hxy
  by_contra hyRemoved
  have hyRemaining : y ∈ F.remainingVertices := by
    change y ∉ F.removedVertices
    exact hyRemoved
  have heq :
      (⟨y, hyRemaining⟩ : F.RemainingVertex) = x :=
    hsubsingleton.elim _ _
  exact hxy.ne (congrArg Subtype.val heq).symm

/-- Every legal cut satisfies the target lower bound in the certificate. -/
theorem everyCut
    (C : StructureSeparatorBoundaryCertificate G H target) :
    ∀ F : StructureFamily G H, F.IsCut → target ≤ F.size := by
  intro F hcut
  by_contra htarget
  have hsize : F.size < target := Nat.lt_of_not_ge htarget
  rcases hcut with ⟨hnonempty, hdisconnected | hsubsingleton⟩
  · obtain ⟨hfinite, hcard⟩ := C.removedCardBound F
    have hsmall :
        F.removedVertices.ncard < C.separatorThreshold :=
      hcard.trans_lt (C.belowTargetFits F.size hsize)
    rcases C.separatorProfile.classify F.removedVertices hfinite hsmall with
      hconnected | ⟨x, hisolated⟩
    · exact hdisconnected hconnected
    · apply htarget
      apply C.isolatedBoundary F x.1 x.2
      intro y hxy
      by_contra hyRemoved
      have hyRemaining : y ∈ F.remainingVertices := by
        change y ∉ F.removedVertices
        exact hyRemoved
      exact hisolated ⟨y, hyRemaining⟩
        (SimpleGraph.induce_adj.mpr hxy)
  · exact htarget (C.subsingletonBoundary F hnonempty hsubsingleton)

end StructureSeparatorBoundaryCertificate

/-- The substructure-connectivity counterpart of the structure certificate. -/
structure SubstructureSeparatorBoundaryCertificate
    {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (target : ℕ) where
  deletionFactor : ℕ
  separatorThreshold : ℕ
  removedCardBound :
    ∀ F : SubstructureFamily G H,
      F.removedVertices.Finite ∧
        F.removedVertices.ncard ≤ deletionFactor * F.size
  belowTargetFits :
    ∀ m, m < target → deletionFactor * m < separatorThreshold
  separatorProfile :
    ConnectedOrIsolatedProfile G separatorThreshold
  isolatedBoundary :
    ∀ (F : SubstructureFamily G H) (x : V),
      x ∈ F.remainingVertices →
      (∀ y, G.Adj x y → y ∈ F.removedVertices) →
      target ≤ F.size
  subsingletonBoundary :
    ∀ F : SubstructureFamily G H,
      Nonempty F.RemainingVertex →
      Subsingleton F.RemainingVertex →
      target ≤ F.size

namespace SubstructureSeparatorBoundaryCertificate

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W} {target : ℕ}

/-- Substructure counterpart of `subsingletonBoundary_of_isolatedBoundary`. -/
theorem subsingletonBoundary_of_isolatedBoundary
    (hisolated :
      ∀ (F : SubstructureFamily G H) (x : V),
        x ∈ F.remainingVertices →
        (∀ y, G.Adj x y → y ∈ F.removedVertices) →
        target ≤ F.size) :
    ∀ F : SubstructureFamily G H,
      Nonempty F.RemainingVertex →
      Subsingleton F.RemainingVertex →
      target ≤ F.size := by
  intro F hnonempty hsubsingleton
  obtain ⟨x⟩ := hnonempty
  apply hisolated F x.1 x.2
  intro y hxy
  by_contra hyRemoved
  have hyRemaining : y ∈ F.remainingVertices := by
    change y ∉ F.removedVertices
    exact hyRemoved
  have heq :
      (⟨y, hyRemaining⟩ : F.RemainingVertex) = x :=
    hsubsingleton.elim _ _
  exact hxy.ne (congrArg Subtype.val heq).symm

/-- Every legal substructure cut satisfies the certified target lower bound. -/
theorem everyCut
    (C : SubstructureSeparatorBoundaryCertificate G H target) :
    ∀ F : SubstructureFamily G H, F.IsCut → target ≤ F.size := by
  intro F hcut
  by_contra htarget
  have hsize : F.size < target := Nat.lt_of_not_ge htarget
  rcases hcut with ⟨hnonempty, hdisconnected | hsubsingleton⟩
  · obtain ⟨hfinite, hcard⟩ := C.removedCardBound F
    have hsmall :
        F.removedVertices.ncard < C.separatorThreshold :=
      hcard.trans_lt (C.belowTargetFits F.size hsize)
    rcases C.separatorProfile.classify F.removedVertices hfinite hsmall with
      hconnected | ⟨x, hisolated⟩
    · exact hdisconnected hconnected
    · apply htarget
      apply C.isolatedBoundary F x.1 x.2
      intro y hxy
      by_contra hyRemoved
      have hyRemaining : y ∈ F.remainingVertices := by
        change y ∉ F.removedVertices
        exact hyRemoved
      exact hisolated ⟨y, hyRemaining⟩
        (SimpleGraph.induce_adj.mpr hxy)
  · exact htarget (C.subsingletonBoundary F hnonempty hsubsingleton)

end SubstructureSeparatorBoundaryCertificate

end TopoProof
