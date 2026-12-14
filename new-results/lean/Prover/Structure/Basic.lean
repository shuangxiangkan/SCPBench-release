import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic

open Set
open scoped SimpleGraph

namespace TopoProof

universe u v

/--
An isolated vertex witnesses disconnection unless the graph has at most one
vertex. This is the graph-theoretic core of the usual "isolate one vertex"
upper-bound construction.
-/
theorem not_connected_or_subsingleton_of_isIsolated
    {V : Type u} {G : SimpleGraph V} (v : V) (hv : G.IsIsolated v) :
    ¬G.Connected ∨ Subsingleton V := by
  by_cases hV : Subsingleton V
  · exact Or.inr hV
  · letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    exact Or.inl fun hG ↦ hG.preconnected.not_isIsolated v hv

/-- A nonempty disconnected graph contains two vertices with no walk between them. -/
theorem exists_not_reachable_of_not_connected
    {V : Type u} {G : SimpleGraph V}
    (hne : Nonempty V) (hG : ¬G.Connected) :
    ∃ u v : V, ¬G.Reachable u v := by
  by_contra h
  apply hG
  letI : Nonempty V := hne
  refine ⟨?_⟩
  intro u v
  by_contra huv
  exact h ⟨u, v, huv⟩

/-- Every image vertex belongs to the unlabelled subgraph of a copy. -/
theorem copy_apply_mem_toSubgraph_verts
    {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H.Copy G) (w : W) :
    f w ∈ f.toSubgraph.verts := by
  simp [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.map_verts]

/-- The vertices of an unlabelled copy are exactly the range of its map. -/
theorem mem_copy_toSubgraph_verts_iff
    {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H.Copy G) (x : V) :
    x ∈ f.toSubgraph.verts ↔ ∃ w, f w = x := by
  simp [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.map_verts]

/--
A finite set of unlabelled subgraphs of `G`, each isomorphic to `H`.

The subgraphs may overlap in vertices. They are not required to be induced,
matching the standard definition of an `H`-structure cut.
-/
structure StructureFamily {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) where
  copies : Set G.Subgraph
  finite_copies : copies.Finite
  isCopy : ∀ S, S ∈ copies → Nonempty (H ≃g S.coe)

namespace StructureFamily

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Number of distinct unlabelled copies in the family. -/
noncomputable def size (F : StructureFamily G H) : ℕ :=
  F.copies.ncard

/--
Build a structure family from a finite collection of injective graph
homomorphisms. Different labelled copies that determine the same unlabelled
subgraph are counted only once.
-/
noncomputable def ofCopyFinset (C : Finset (H.Copy G)) :
    StructureFamily G H where
  copies := SimpleGraph.Copy.toSubgraph '' (C : Set (H.Copy G))
  finite_copies := C.finite_toSet.image _
  isCopy := by
    rintro S ⟨f, _, rfl⟩
    exact ⟨f.isoToSubgraph⟩

/-- A family built from `k` labelled copies contains at most `k` members. -/
theorem size_ofCopyFinset_le (C : Finset (H.Copy G)) :
    (ofCopyFinset C).size ≤ C.card := by
  simpa [size, ofCopyFinset] using
    (Set.ncard_image_le (f := SimpleGraph.Copy.toSubgraph)
      (s := (C : Set (H.Copy G))))

/-- Vertices deleted by the union of all copies in the family. -/
def removedVertices (F : StructureFamily G H) : Set V :=
  {v | ∃ S, S ∈ F.copies ∧ v ∈ S.verts}

/--
A family of copies of a finite graph removes at most one full copy's worth of
vertices per family member. Overlap can only decrease the union cardinality.
-/
theorem removedVertices_ncard_le [Fintype W] (F : StructureFamily G H) :
    F.removedVertices.Finite ∧
      F.removedVertices.ncard ≤ Fintype.card W * F.size := by
  classical
  let C : Finset G.Subgraph := F.finite_copies.toFinset
  have hremoved :
      F.removedVertices = ⋃ S ∈ C, S.verts := by
    ext x
    simp [removedVertices, C]
  have hcopy_finite :
      ∀ S ∈ C, S.verts.Finite := by
    intro S hSC
    have hS : S ∈ F.copies := by
      simpa [C] using hSC
    let e := Classical.choice (F.isCopy S hS)
    letI : Fintype S.verts := Fintype.ofEquiv W e.toEquiv
    exact Set.toFinite S.verts
  have hcopy_card :
      ∀ S ∈ C, S.verts.ncard = Fintype.card W := by
    intro S hSC
    have hS : S ∈ F.copies := by
      simpa [C] using hSC
    let e := Classical.choice (F.isCopy S hS)
    letI : Fintype S.verts := Fintype.ofEquiv W e.toEquiv
    rw [← Set.fintypeCard_eq_ncard]
    exact Fintype.card_congr e.toEquiv.symm
  have hCcard : C.card = F.size := by
    change F.finite_copies.toFinset.card = F.copies.ncard
    exact (Set.ncard_eq_toFinset_card F.copies F.finite_copies).symm
  constructor
  · rw [hremoved]
    exact C.finite_toSet.biUnion hcopy_finite
  · rw [hremoved]
    calc
      (⋃ S ∈ C, S.verts).ncard ≤
          ∑ S ∈ C, S.verts.ncard :=
        Finset.set_ncard_biUnion_le C _
      _ = ∑ _S ∈ C, Fintype.card W := by
        apply Finset.sum_congr rfl
        exact hcopy_card
      _ = Fintype.card W * C.card := by simp [Nat.mul_comm]
      _ = Fintype.card W * F.size := by rw [hCcard]

/-- Vertices that remain after deleting a structure family. -/
def remainingVertices (F : StructureFamily G H) : Set V :=
  F.removedVerticesᶜ

/-- The vertex type of the graph left after deletion. -/
abbrev RemainingVertex (F : StructureFamily G H) :=
  F.remainingVertices

/-- The graph induced by all vertices not deleted by the family. -/
def remainingGraph (F : StructureFamily G H) : SimpleGraph F.RemainingVertex :=
  SimpleGraph.induce F.remainingVertices G

/--
The standard structure-cut condition.

The remaining graph must be nonempty, and it must either be disconnected or
have exactly one vertex. Requiring nonemptiness prevents deleting the whole
host graph from being accepted as a cut.
-/
def IsCut (F : StructureFamily G H) : Prop :=
  Nonempty F.RemainingVertex ∧
    (¬F.remainingGraph.Connected ∨ Subsingleton F.RemainingVertex)

/-- An isolated remaining vertex is enough to certify a structure cut. -/
theorem isCut_of_isolated (F : StructureFamily G H)
    (u : F.RemainingVertex) (hu : F.remainingGraph.IsIsolated u) :
    F.IsCut :=
  ⟨⟨u⟩, not_connected_or_subsingleton_of_isIsolated u hu⟩

/--
If a vertex itself remains while every one of its original neighbors is
deleted, then the family is a structure cut.
-/
theorem isCut_of_neighbors_removed (F : StructureFamily G H) (u : V)
    (hu : u ∈ F.remainingVertices)
    (hneighbors : ∀ v, G.Adj u v → v ∈ F.removedVertices) :
    F.IsCut := by
  apply F.isCut_of_isolated ⟨u, hu⟩
  intro v hadj
  have host_adj : G.Adj u v := SimpleGraph.induce_adj.mp hadj
  have hv_removed := hneighbors v host_adj
  have hv_remaining := v.property
  change v.1 ∉ F.removedVertices at hv_remaining
  exact hv_remaining hv_removed

end StructureFamily

/--
A finite family of connected subgraphs of `H` copied into `G`.

For every removed subgraph `S` of `G`, the witness `T` is a connected subgraph
of `H` isomorphic to `S`. This captures standard substructure-connectivity
semantics without requiring either copy to be induced.
-/
structure SubstructureFamily {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) where
  copies : Set G.Subgraph
  finite_copies : copies.Finite
  isSubcopy :
    ∀ S, S ∈ copies →
      ∃ T : H.Subgraph, T.Connected ∧ Nonempty (T.coe ≃g S.coe)

namespace SubstructureFamily

variable {V : Type u} {W : Type v}
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Number of distinct unlabelled substructure copies in the family. -/
noncomputable def size (F : SubstructureFamily G H) : ℕ :=
  F.copies.ncard

/-- Vertices deleted by the union of all substructure copies. -/
def removedVertices (F : SubstructureFamily G H) : Set V :=
  {v | ∃ S, S ∈ F.copies ∧ v ∈ S.verts}

/--
A family of connected subgraphs copied from a finite host structure removes
at most `|V(H)|` vertices per family member.
-/
theorem removedVertices_ncard_le [Fintype W]
    (F : SubstructureFamily G H) :
    F.removedVertices.Finite ∧
      F.removedVertices.ncard ≤ Fintype.card W * F.size := by
  classical
  let C : Finset G.Subgraph := F.finite_copies.toFinset
  have hremoved :
      F.removedVertices = ⋃ S ∈ C, S.verts := by
    ext x
    simp [removedVertices, C]
  have hcopy_finite :
      ∀ S ∈ C, S.verts.Finite := by
    intro S hSC
    have hS : S ∈ F.copies := by
      simpa [C] using hSC
    obtain ⟨T, _, ⟨e⟩⟩ := F.isSubcopy S hS
    letI : Fintype S.verts := Fintype.ofEquiv T.verts e.toEquiv
    exact Set.toFinite S.verts
  have hcopy_card_le :
      ∀ S ∈ C, S.verts.ncard ≤ Fintype.card W := by
    intro S hSC
    have hS : S ∈ F.copies := by
      simpa [C] using hSC
    obtain ⟨T, _, ⟨e⟩⟩ := F.isSubcopy S hS
    letI : Fintype S.verts := Fintype.ofEquiv T.verts e.toEquiv
    rw [← Set.fintypeCard_eq_ncard]
    calc
      Fintype.card S.verts = Fintype.card T.verts :=
        Fintype.card_congr e.toEquiv.symm
      _ ≤ Fintype.card W := Fintype.card_subtype_le _
  have hCcard : C.card = F.size := by
    change F.finite_copies.toFinset.card = F.copies.ncard
    exact (Set.ncard_eq_toFinset_card F.copies F.finite_copies).symm
  constructor
  · rw [hremoved]
    exact C.finite_toSet.biUnion hcopy_finite
  · rw [hremoved]
    calc
      (⋃ S ∈ C, S.verts).ncard ≤
          ∑ S ∈ C, S.verts.ncard :=
        Finset.set_ncard_biUnion_le C _
      _ ≤ ∑ _S ∈ C, Fintype.card W := by
        exact Finset.sum_le_sum fun S hS => hcopy_card_le S hS
      _ = Fintype.card W * C.card := by simp [Nat.mul_comm]
      _ = Fintype.card W * F.size := by rw [hCcard]

/-- Vertices that remain after deleting a substructure family. -/
def remainingVertices (F : SubstructureFamily G H) : Set V :=
  F.removedVerticesᶜ

/-- The vertex type of the graph left after deletion. -/
abbrev RemainingVertex (F : SubstructureFamily G H) :=
  F.remainingVertices

/-- The graph induced by all vertices not deleted by the family. -/
def remainingGraph (F : SubstructureFamily G H) :
    SimpleGraph F.RemainingVertex :=
  SimpleGraph.induce F.remainingVertices G

/-- Standard substructure-cut condition, excluding deletion of every vertex. -/
def IsCut (F : SubstructureFamily G H) : Prop :=
  Nonempty F.RemainingVertex ∧
    (¬F.remainingGraph.Connected ∨ Subsingleton F.RemainingVertex)

/-- An isolated remaining vertex is enough to certify a substructure cut. -/
theorem isCut_of_isolated (F : SubstructureFamily G H)
    (u : F.RemainingVertex) (hu : F.remainingGraph.IsIsolated u) :
    F.IsCut :=
  ⟨⟨u⟩, not_connected_or_subsingleton_of_isIsolated u hu⟩

/--
If a vertex itself remains while all of its original neighbors are deleted,
then the family is a substructure cut.
-/
theorem isCut_of_neighbors_removed (F : SubstructureFamily G H) (u : V)
    (hu : u ∈ F.remainingVertices)
    (hneighbors : ∀ v, G.Adj u v → v ∈ F.removedVertices) :
    F.IsCut := by
  apply F.isCut_of_isolated ⟨u, hu⟩
  intro v hadj
  have host_adj : G.Adj u v := SimpleGraph.induce_adj.mp hadj
  have hv_removed := hneighbors v host_adj
  have hv_remaining := v.property
  change v.1 ∉ F.removedVertices at hv_remaining
  exact hv_remaining hv_removed

end SubstructureFamily

end TopoProof
