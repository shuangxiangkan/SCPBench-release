import Prover.Structure.Basic

open Set
open scoped SimpleGraph

namespace TopoProof

universe u v

/--
An indexed family of copies that avoids one anchor vertex and covers all of
its neighbors. The index count is an explicit upper bound; duplicate unlabelled
copies are harmless because `StructureFamily` deduplicates them.
-/
structure IndexedBoundaryCoverCertificate
    {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (anchor : V) (count : ℕ) where
  copy : Fin count → H.Copy G
  anchorAvoided : ∀ i w, copy i w ≠ anchor
  coversBoundary :
    ∀ x, G.Adj anchor x → ∃ i w, copy i w = x

namespace IndexedBoundaryCoverCertificate

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable {anchor : V} {count : ℕ}

/-- The unlabelled structure family represented by an indexed certificate. -/
noncomputable def family
    (C : IndexedBoundaryCoverCertificate G H anchor count) :
    StructureFamily G H := by
  classical
  exact StructureFamily.ofCopyFinset (Finset.univ.image C.copy)

theorem copy_mem_family
    (C : IndexedBoundaryCoverCertificate G H anchor count)
    (i : Fin count) :
    (C.copy i).toSubgraph ∈ C.family.copies := by
  classical
  change
    (C.copy i).toSubgraph ∈
      (StructureFamily.ofCopyFinset
        (Finset.univ.image C.copy)).copies
  refine ⟨C.copy i, ?_, rfl⟩
  simp

/-- The represented family contains at most the declared number of copies. -/
theorem family_size_le
    (C : IndexedBoundaryCoverCertificate G H anchor count) :
    C.family.size ≤ count := by
  classical
  change
    (StructureFamily.ofCopyFinset
      (Finset.univ.image C.copy)).size ≤ count
  calc
    (StructureFamily.ofCopyFinset
        (Finset.univ.image C.copy)).size ≤
        (Finset.univ.image C.copy).card :=
      StructureFamily.size_ofCopyFinset_le _
    _ ≤ (Finset.univ : Finset (Fin count)).card :=
      Finset.card_image_le
    _ = count := by simp

/-- No represented copy deletes the anchor. -/
theorem anchor_mem_remaining
    (C : IndexedBoundaryCoverCertificate G H anchor count) :
    anchor ∈ C.family.remainingVertices := by
  classical
  change anchor ∉ C.family.removedVertices
  rintro ⟨S, hS, hanchor⟩
  change
    S ∈ (StructureFamily.ofCopyFinset
      (Finset.univ.image C.copy)).copies at hS
  rcases hS with ⟨f, hf, rfl⟩
  rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
  rw [mem_copy_toSubgraph_verts_iff] at hanchor
  obtain ⟨w, hw⟩ := hanchor
  exact C.anchorAvoided i w hw

/-- Every neighbor of the anchor is deleted by a represented copy. -/
theorem covers_neighbors
    (C : IndexedBoundaryCoverCertificate G H anchor count)
    (x : V) (hx : G.Adj anchor x) :
    x ∈ C.family.removedVertices := by
  obtain ⟨i, w, hw⟩ := C.coversBoundary x hx
  refine ⟨(C.copy i).toSubgraph, C.copy_mem_family i, ?_⟩
  rw [← hw]
  exact copy_apply_mem_toSubgraph_verts (C.copy i) w

/-- An indexed boundary cover always yields a legal structure cut. -/
theorem family_isCut
    (C : IndexedBoundaryCoverCertificate G H anchor count) :
    C.family.IsCut :=
  C.family.isCut_of_neighbors_removed anchor
    C.anchor_mem_remaining C.covers_neighbors

/-- Package the represented family as the standard upper-cut obligation. -/
theorem exists_cut
    (C : IndexedBoundaryCoverCertificate G H anchor count) :
    ∃ F : StructureFamily G H, F.IsCut ∧ F.size ≤ count :=
  ⟨C.family, C.family_isCut, C.family_size_le⟩

end IndexedBoundaryCoverCertificate

/--
A checkable upper-bound certificate based on isolating a nonempty anchor set.

An anchor vertex survives, and either a vertex outside the anchor survives or
the whole remainder is a singleton. Every host-graph edge leaving the anchor
ends at a removed vertex, so the two surviving regions cannot be connected in
the nondegenerate case.
-/
structure StructureBoundaryCoverCertificate
    {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (F : StructureFamily G H) where
  anchor : Set V
  anchorSurvivor :
    ∃ u, u ∈ anchor ∧ u ∈ F.remainingVertices
  separatedOrSubsingleton :
    (∃ v, v ∈ F.remainingVertices ∧ v ∉ anchor) ∨
      Subsingleton F.RemainingVertex
  boundaryRemoved :
    ∀ u, u ∈ anchor → ∀ v, G.Adj u v → v ∉ anchor →
      v ∈ F.removedVertices

namespace StructureBoundaryCoverCertificate

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : StructureFamily G H}

/-- A valid boundary-cover certificate produces a legal structure cut. -/
theorem isCut (C : StructureBoundaryCoverCertificate F) : F.IsCut := by
  obtain ⟨u, huAnchor, huRemaining⟩ := C.anchorSurvivor
  rcases C.separatedOrSubsingleton with
    ⟨v, hvRemaining, hvOutside⟩ | hsubsingleton
  · let A : Set F.RemainingVertex := {x | x.1 ∈ C.anchor}
    let S : F.remainingGraph.Subgraph :=
      (⊤ : F.remainingGraph.Subgraph).induce A
    have hclosed :
        ∀ x ∈ S.verts, ∀ y, F.remainingGraph.Adj x y → S.Adj x y := by
      intro x hx y hxy
      have hxAnchor : x.1 ∈ C.anchor := by
        simpa [S, A] using hx
      have hyAnchor : y.1 ∈ C.anchor := by
        by_contra hyOutside
        have hyRemoved :=
          C.boundaryRemoved x.1 hxAnchor y.1
            (SimpleGraph.induce_adj.mp hxy) hyOutside
        have hySurvives := y.property
        change y.1 ∉ F.removedVertices at hySurvives
        exact hySurvives hyRemoved
      simp [S, A, hxAnchor, hyAnchor, hxy]
    refine ⟨⟨⟨u, huRemaining⟩⟩, Or.inl ?_⟩
    intro hconnected
    have hreachable :
        F.remainingGraph.Reachable
          ⟨u, huRemaining⟩ ⟨v, hvRemaining⟩ :=
      hconnected _ _
    have hvS :
        (⟨v, hvRemaining⟩ : F.RemainingVertex) ∈ S.verts :=
      hreachable.mem_subgraphVerts hclosed (by simp [S, A, huAnchor])
    exact hvOutside (by simpa [S, A] using hvS)
  · exact ⟨⟨⟨u, huRemaining⟩⟩, Or.inr hsubsingleton⟩

end StructureBoundaryCoverCertificate

/--
The substructure-connectivity counterpart of
`StructureBoundaryCoverCertificate`.
-/
structure SubstructureBoundaryCoverCertificate
    {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (F : SubstructureFamily G H) where
  anchor : Set V
  anchorSurvivor :
    ∃ u, u ∈ anchor ∧ u ∈ F.remainingVertices
  separatedOrSubsingleton :
    (∃ v, v ∈ F.remainingVertices ∧ v ∉ anchor) ∨
      Subsingleton F.RemainingVertex
  boundaryRemoved :
    ∀ u, u ∈ anchor → ∀ v, G.Adj u v → v ∉ anchor →
      v ∈ F.removedVertices

namespace SubstructureBoundaryCoverCertificate

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : SubstructureFamily G H}

/-- A valid boundary-cover certificate produces a legal substructure cut. -/
theorem isCut (C : SubstructureBoundaryCoverCertificate F) : F.IsCut := by
  obtain ⟨u, huAnchor, huRemaining⟩ := C.anchorSurvivor
  rcases C.separatedOrSubsingleton with
    ⟨v, hvRemaining, hvOutside⟩ | hsubsingleton
  · let A : Set F.RemainingVertex := {x | x.1 ∈ C.anchor}
    let S : F.remainingGraph.Subgraph :=
      (⊤ : F.remainingGraph.Subgraph).induce A
    have hclosed :
        ∀ x ∈ S.verts, ∀ y, F.remainingGraph.Adj x y → S.Adj x y := by
      intro x hx y hxy
      have hxAnchor : x.1 ∈ C.anchor := by
        simpa [S, A] using hx
      have hyAnchor : y.1 ∈ C.anchor := by
        by_contra hyOutside
        have hyRemoved :=
          C.boundaryRemoved x.1 hxAnchor y.1
            (SimpleGraph.induce_adj.mp hxy) hyOutside
        have hySurvives := y.property
        change y.1 ∉ F.removedVertices at hySurvives
        exact hySurvives hyRemoved
      simp [S, A, hxAnchor, hyAnchor, hxy]
    refine ⟨⟨⟨u, huRemaining⟩⟩, Or.inl ?_⟩
    intro hconnected
    have hreachable :
        F.remainingGraph.Reachable
          ⟨u, huRemaining⟩ ⟨v, hvRemaining⟩ :=
      hconnected _ _
    have hvS :
        (⟨v, hvRemaining⟩ : F.RemainingVertex) ∈ S.verts :=
      hreachable.mem_subgraphVerts hclosed (by simp [S, A, huAnchor])
    exact hvOutside (by simpa [S, A] using hvS)
  · exact ⟨⟨⟨u, huRemaining⟩⟩, Or.inr hsubsingleton⟩

end SubstructureBoundaryCoverCertificate

end TopoProof
