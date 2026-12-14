import Prover.Contracts.StructureCapacity
import Prover.Structures.Star
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Set
open scoped SimpleGraph BigOperators

namespace TopoProof

universe u

variable {V : Type u}

/--
In a graph with independent neighborhoods and at most two common neighbors,
a copy of any star `K_{1,m}` that avoids `x` contains at most two neighbors
of `x`.
-/
theorem starCopy_neighbor_card_le_two_of_local_geometry
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hcommon :
      ∀ x y : V, x ≠ y →
        Fintype.card (G.commonNeighbors x y) ≤ 2)
    {m : ℕ} (x : V) (S : G.Subgraph)
    (hcopy : Nonempty ((star m) ≃g S.coe))
    (havoid : x ∉ S.verts) :
    (G.neighborFinset x ∩ S.verts.toFinite.toFinset).card ≤ 2 := by
  classical
  let A := G.neighborFinset x ∩ S.verts.toFinite.toFinset
  let e := Classical.choice hcopy
  let B := Finset.univ.filter fun w : Fin 1 ⊕ Fin m =>
    G.Adj x (e w).1
  let f : ↥A → ↥B := fun v =>
    let sv : S.verts :=
      ⟨v.1, by simpa [A] using (Finset.mem_inter.mp v.2).2⟩
    ⟨e.symm sv, by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e.apply_symm_apply]
      simpa only [sv] using
        (G.mem_neighborFinset x v.1).mp
          (Finset.mem_inter.mp v.2).1⟩
  have hf : Function.Injective f := by
    intro v w hvw
    have hmodel : (f v).1 = (f w).1 :=
      congrArg Subtype.val hvw
    have hcopyVertex := congrArg e hmodel
    dsimp [f] at hcopyVertex
    simp only [e.apply_symm_apply] at hcopyVertex
    exact Subtype.ext
      (congrArg (fun s : S.verts => s.1) hcopyVertex)
  have hAB : A.card ≤ B.card := by
    simpa only [Fintype.card_coe] using
      (Fintype.card_le_of_injective f hf)
  have heval_injective :
      Function.Injective (fun w : Fin 1 ⊕ Fin m => (e w).1) := by
    intro a b hab
    exact e.injective (Subtype.ext hab)
  have hcenter_mem : (e (starCenter m)).1 ∈ S.verts :=
    (e (starCenter m)).2
  have hB : B.card ≤ 2 := by
    by_cases hc : starCenter m ∈ B
    · have hsubset : B ⊆ {starCenter m} := by
        intro w hw
        by_contra hwc
        have hxc : G.Adj x (e (starCenter m)).1 := by
          simpa [B] using hc
        have hxw : G.Adj x (e w).1 := by
          simpa [B] using hw
        have hcw : G.Adj (e (starCenter m)).1 (e w).1 := by
          rcases w with a | i
          · exfalso
            apply hwc
            simp [starCenter, Fin.eq_zero a]
          · have hadjS :
                S.coe.Adj (e (starCenter m)) (e (starLeaf i)) :=
              e.map_rel_iff.mpr (star_center_leaf_adj i)
            change S.Adj (e (starCenter m)).1 (e (starLeaf i)).1 at hadjS
            simpa [starLeaf] using S.adj_sub hadjS
        exact False.elim ((hneighborhood x _ _ hxc hxw) hcw)
      calc
        B.card ≤ ({starCenter m} : Finset (Fin 1 ⊕ Fin m)).card :=
          Finset.card_le_card hsubset
        _ ≤ 2 := by simp
    · let eval : Fin 1 ⊕ Fin m → V := fun w => (e w).1
      have hxc : x ≠ eval (starCenter m) := by
        intro h
        apply havoid
        rw [h]
        exact hcenter_mem
      have hsubset :
          B.image eval ⊆
            (G.commonNeighbors x (eval (starCenter m))).toFinset := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        apply Set.mem_toFinset.mpr
        constructor
        · simpa [B, eval] using hw
        · rcases w with a | i
          · exfalso
            apply hc
            simpa [starCenter, Fin.eq_zero a] using hw
          · have hadjS :
                S.coe.Adj (e (starCenter m)) (e (starLeaf i)) :=
              e.map_rel_iff.mpr (star_center_leaf_adj i)
            change S.Adj (e (starCenter m)).1 (e (starLeaf i)).1 at hadjS
            simpa [eval, starLeaf] using S.adj_sub hadjS
      calc
        B.card = (B.image eval).card := by
          symm
          exact Finset.card_image_of_injective B heval_injective
        _ ≤ (G.commonNeighbors x (eval (starCenter m))).toFinset.card :=
          Finset.card_le_card hsubset
        _ = Fintype.card (G.commonNeighbors x (eval (starCenter m))) :=
          Set.toFinset_card _
        _ ≤ 2 := hcommon x (eval (starCenter m)) hxc
  exact hAB.trans hB

/--
If copies of `K_{1,m}` avoid a surviving vertex and cover all of its
neighbors, local star capacity forces twice the family size to dominate the
vertex degree.
-/
theorem star_removed_neighbors_boundary_of_local_geometry
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hcommon :
      ∀ x y : V, x ≠ y →
        Fintype.card (G.commonNeighbors x y) ≤ 2)
    {m : ℕ} (F : StructureFamily G (star m)) (x : V)
    (hx : x ∈ F.remainingVertices)
    (hremoved : ∀ y, G.Adj x y → y ∈ F.removedVertices) :
    G.degree x ≤ 2 * F.size := by
  classical
  let C : Finset G.Subgraph := F.finite_copies.toFinset
  let A : G.Subgraph → Finset V := fun S =>
    G.neighborFinset x ∩ S.verts.toFinite.toFinset
  have hcover : G.neighborFinset x ⊆ C.biUnion A := by
    intro y hy
    obtain ⟨S, hS, hyS⟩ :=
      hremoved y ((G.mem_neighborFinset x y).mp hy)
    apply Finset.mem_biUnion.mpr
    refine ⟨S, ?_, ?_⟩
    · simpa [C] using hS
    · simp [A, hy, hyS]
  have hlocal : ∀ S ∈ C, (A S).card ≤ 2 := by
    intro S hSC
    have hS : S ∈ F.copies := by
      simpa [C] using hSC
    have havoid : x ∉ S.verts := by
      intro hxS
      exact hx ⟨S, hS, hxS⟩
    exact
      starCopy_neighbor_card_le_two_of_local_geometry
        G hneighborhood hcommon x S (F.isCopy S hS) havoid
  have hCcard : C.card = F.size := by
    change F.finite_copies.toFinset.card = F.copies.ncard
    exact (Set.ncard_eq_toFinset_card F.copies F.finite_copies).symm
  calc
    G.degree x = (G.neighborFinset x).card := rfl
    _ ≤ (C.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ S ∈ C, (A S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ C, 2 := by
      exact Finset.sum_le_sum fun S hS => hlocal S hS
    _ = 2 * C.card := by simp [Nat.mul_comm]
    _ = 2 * F.size := by rw [hCcard]

/--
In a graph whose neighborhoods are independent, a copy of `K_{1,2}`
contains at most two neighbors of any fixed vertex.
-/
theorem starCopy_neighbor_card_le_two_of_neighbors_not_adj
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (x : V) (S : G.Subgraph)
    (hcopy : Nonempty ((star 2) ≃g S.coe)) :
    (G.neighborFinset x ∩ S.verts.toFinite.toFinset).card ≤ 2 := by
  classical
  let A := G.neighborFinset x ∩ S.verts.toFinite.toFinset
  let e := Classical.choice hcopy
  let B := Finset.univ.filter fun w : Fin 1 ⊕ Fin 2 =>
    G.Adj x (e w).1
  let f : ↥A → ↥B := fun v =>
    let sv : S.verts :=
      ⟨v.1, by simpa [A] using (Finset.mem_inter.mp v.2).2⟩
    ⟨e.symm sv, by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e.apply_symm_apply]
      simpa only [sv] using
        (G.mem_neighborFinset x v.1).mp
          (Finset.mem_inter.mp v.2).1⟩
  have hf : Function.Injective f := by
    intro v w hvw
    have hmodel : (f v).1 = (f w).1 :=
      congrArg Subtype.val hvw
    have hcopyVertex := congrArg e hmodel
    dsimp [f] at hcopyVertex
    simp only [e.apply_symm_apply] at hcopyVertex
    exact Subtype.ext
      (congrArg (fun s : S.verts => s.1) hcopyVertex)
  have hAB : A.card ≤ B.card := by
    simpa only [Fintype.card_coe] using
      (Fintype.card_le_of_injective f hf)
  let c : Fin 1 ⊕ Fin 2 := starCenter 2
  let l : Fin 1 ⊕ Fin 2 := starLeaf (0 : Fin 2)
  have hadjS : S.coe.Adj (e c) (e l) :=
    e.map_rel_iff.mpr (star_center_leaf_adj (0 : Fin 2))
  have hadjG : G.Adj (e c).1 (e l).1 := by
    change S.Adj (e c).1 (e l).1 at hadjS
    exact S.adj_sub hadjS
  have hnotboth : ¬(c ∈ B ∧ l ∈ B) := by
    rintro ⟨hc, hl⟩
    have hxc : G.Adj x (e c).1 := by
      simpa [B] using hc
    have hxl : G.Adj x (e l).1 := by
      simpa [B] using hl
    exact (hneighborhood x (e c).1 (e l).1 hxc hxl) hadjG
  have hB : B.card ≤ 2 := by
    by_contra h
    have hthree : 3 ≤ B.card := by omega
    have heq : B = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ B)
      simpa using hthree
    apply hnotboth
    constructor <;> simp [heq]
  exact hAB.trans hB

/--
If a family of `K_{1,2}` copies removes every neighbor of one vertex, then
twice the number of copies is at least that vertex's degree.
-/
theorem starTwo_removed_neighbors_boundary_of_neighbors_not_adj
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (F : StructureFamily G (star 2)) (x : V)
    (hremoved :
      ∀ y, G.Adj x y → y ∈ F.removedVertices) :
    G.degree x ≤ 2 * F.size := by
  classical
  let C : Finset G.Subgraph := F.finite_copies.toFinset
  let A : G.Subgraph → Finset V := fun S =>
    G.neighborFinset x ∩ S.verts.toFinite.toFinset
  have hcover : G.neighborFinset x ⊆ C.biUnion A := by
    intro y hy
    obtain ⟨S, hS, hyS⟩ :=
      hremoved y ((G.mem_neighborFinset x y).mp hy)
    apply Finset.mem_biUnion.mpr
    refine ⟨S, ?_, ?_⟩
    · simpa [C] using hS
    · simp [A, hy, hyS]
  have hlocal : ∀ S ∈ C, (A S).card ≤ 2 := by
    intro S hSC
    have hS : S ∈ F.copies := by
      simpa [C] using hSC
    exact
      starCopy_neighbor_card_le_two_of_neighbors_not_adj
        G hneighborhood x S (F.isCopy S hS)
  have hCcard : C.card = F.size := by
    change F.finite_copies.toFinset.card = F.copies.ncard
    exact (Set.ncard_eq_toFinset_card F.copies F.finite_copies).symm
  calc
    G.degree x = (G.neighborFinset x).card := rfl
    _ ≤ (C.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ S ∈ C, (A S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ C, 2 := by
      exact Finset.sum_le_sum fun S hS => hlocal S hS
    _ = 2 * C.card := by simp [Nat.mul_comm]
    _ = 2 * F.size := by rw [hCcard]

/--
Without any local graph assumption, a `K_{1,2}` copy can cover at most all
three of its vertices. This weaker capacity is useful when the topology's
ordinary connectivity threshold already proves the desired lower bound.
-/
noncomputable def starTwoDeletionBudgetCapacityContract
    [Finite V] (G : SimpleGraph V) :
    StructureCapacityContract G (star 2) where
  deletionFactor := 3
  boundaryCapacity := 3
  removedCardBound := starTwo_removed_card_bound G
  removedNeighborsBoundary := by
    intro F x hremoved
    obtain ⟨hfinite, hcard⟩ :=
      starTwo_removed_card_bound G F
    exact
      (Set.ncard_le_ncard
        (fun _ hy => hremoved _ hy) hfinite).trans hcard

/--
`K_{1,2}` has deletion factor three and neighbor-boundary capacity two in
every finite graph whose neighborhoods are independent.
-/
noncomputable def starTwoStructureCapacityContract
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z) :
    StructureCapacityContract G (star 2) where
  deletionFactor := 3
  boundaryCapacity := 2
  removedCardBound := starTwo_removed_card_bound G
  removedNeighborsBoundary := by
    intro F x hremoved
    rw [← Set.fintypeCard_eq_ncard]
    rw [SimpleGraph.card_neighborSet_eq_degree]
    exact
      starTwo_removed_neighbors_boundary_of_neighbors_not_adj
        G hneighborhood F x hremoved

end TopoProof
