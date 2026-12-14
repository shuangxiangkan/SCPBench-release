import Prover.Contracts.StructureCapacity
import Prover.Structures.Star
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Set
open scoped SimpleGraph BigOperators

namespace TopoProof

universe u

variable {V : Type u}

/--
In a graph with independent neighborhoods, an edge contains at most one
neighbor of a fixed vertex.
-/
theorem starOneCopy_neighbor_card_le_one_of_neighbors_not_adj
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (x : V) (S : G.Subgraph)
    (hcopy : Nonempty ((star 1) ≃g S.coe)) :
    (G.neighborFinset x ∩ S.verts.toFinite.toFinset).card ≤ 1 := by
  classical
  let A := G.neighborFinset x ∩ S.verts.toFinite.toFinset
  let e := Classical.choice hcopy
  let B := Finset.univ.filter fun w : Fin 1 ⊕ Fin 1 =>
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
  let c : Fin 1 ⊕ Fin 1 := starCenter 1
  let l : Fin 1 ⊕ Fin 1 := starLeaf (0 : Fin 1)
  have hadjS : S.coe.Adj (e c) (e l) :=
    e.map_rel_iff.mpr (star_center_leaf_adj (0 : Fin 1))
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
  have hB : B.card ≤ 1 := by
    by_contra h
    have htwo : 2 ≤ B.card := by omega
    have heq : B = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ B)
      simpa using htwo
    apply hnotboth
    constructor <;> simp [heq]
  exact hAB.trans hB

/--
If edge copies remove every neighbor of one vertex, their number is at least
the degree of that vertex.
-/
theorem starOne_removed_neighbors_boundary_of_neighbors_not_adj
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (F : StructureFamily G (star 1)) (x : V)
    (hremoved :
      ∀ y, G.Adj x y → y ∈ F.removedVertices) :
    G.degree x ≤ F.size := by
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
  have hlocal : ∀ S ∈ C, (A S).card ≤ 1 := by
    intro S hSC
    have hS : S ∈ F.copies := by
      simpa [C] using hSC
    exact
      starOneCopy_neighbor_card_le_one_of_neighbors_not_adj
        G hneighborhood x S (F.isCopy S hS)
  have hCcard : C.card = F.size := by
    change F.finite_copies.toFinset.card = F.copies.ncard
    exact (Set.ncard_eq_toFinset_card F.copies F.finite_copies).symm
  calc
    G.degree x = (G.neighborFinset x).card := rfl
    _ ≤ (C.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ S ∈ C, (A S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ C, 1 := by
      exact Finset.sum_le_sum fun S hS => hlocal S hS
    _ = C.card := by simp
    _ = F.size := hCcard

/--
`K_{1,1}` has deletion factor two and isolated-boundary capacity one in
every finite graph whose neighborhoods are independent.
-/
noncomputable def starOneStructureCapacityContract
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z) :
    StructureCapacityContract G (star 1) where
  deletionFactor := 2
  boundaryCapacity := 1
  removedCardBound := by
    intro F
    simpa using F.removedVertices_ncard_le
  removedNeighborsBoundary := by
    intro F x hremoved
    rw [← Set.fintypeCard_eq_ncard]
    rw [SimpleGraph.card_neighborSet_eq_degree]
    simpa using
      starOne_removed_neighbors_boundary_of_neighbors_not_adj
        G hneighborhood F x hremoved

end TopoProof
