import Prover.Certificates.EdgeStarCapacity
import Prover.Topologies.SpinedCubeRigidity

open Set
open scoped SimpleGraph

namespace TopoProof

universe u

variable {V : Type u}

/-- The external vertex boundary of an oriented edge. -/
def edgeBoundaryFinset
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : Finset V :=
  (G.neighborFinset x).erase y ∪
    (G.neighborFinset y).erase x

/-- An edge copy containing `u` contains a second vertex adjacent to `u`. -/
theorem exists_other_vertex_of_starOne_copy
    (G : SimpleGraph V) (S : G.Subgraph)
    (hcopy : Nonempty ((star 1) ≃g S.coe))
    (u : V) (hu : u ∈ S.verts) :
    ∃ w : V, G.Adj u w ∧ w ∈ S.verts := by
  let e := Classical.choice hcopy
  let su : S.verts := ⟨u, hu⟩
  cases ha : e.symm su with
  | inl i =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    let sw := e (starLeaf (0 : Fin 1))
    refine ⟨sw.1, ?_, sw.2⟩
    have hsu : e (starCenter 1) = su := by
      have h := e.apply_symm_apply su
      simpa [ha, starCenter] using h
    have hadjS :
        S.coe.Adj (e (starCenter 1)) sw :=
      e.map_rel_iff.mpr (star_center_leaf_adj (0 : Fin 1))
    have hadjG := S.adj_sub hadjS
    have huval :
        (e (starCenter 1)).1 = u :=
      congrArg Subtype.val hsu
    rw [huval] at hadjG
    exact hadjG
  | inr i =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    let sw := e (starCenter 1)
    refine ⟨sw.1, ?_, sw.2⟩
    have hsu : e (starLeaf (0 : Fin 1)) = su := by
      have h := e.apply_symm_apply su
      simpa [ha, starLeaf] using h
    have hadjS :
        S.coe.Adj (e (starLeaf (0 : Fin 1))) sw := by
      rw [SimpleGraph.adj_comm]
      exact
        e.map_rel_iff.mpr
          (star_center_leaf_adj (0 : Fin 1))
    have hadjG := S.adj_sub hadjS
    have huval :
        (e (starLeaf (0 : Fin 1))).1 = u :=
      congrArg Subtype.val hsu
    rw [huval] at hadjG
    exact hadjG

/-- The external boundary of an edge in a `d`-regular triangle-free graph has size `2d-2`. -/
theorem card_edgeBoundaryFinset
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hdegree : ∀ z, G.degree z = d)
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    {x y : V} (hxy : G.Adj x y) :
    (edgeBoundaryFinset G x y).card = 2 * d - 2 := by
  let A := (G.neighborFinset x).erase y
  let B := (G.neighborFinset y).erase x
  have hAcard : A.card = d - 1 := by
    rw [Finset.card_erase_of_mem]
    · exact congrArg (fun k => k - 1) (hdegree x)
    · exact (G.mem_neighborFinset x y).mpr hxy
  have hBcard : B.card = d - 1 := by
    rw [Finset.card_erase_of_mem]
    · exact congrArg (fun k => k - 1) (hdegree y)
    · exact (G.mem_neighborFinset y x).mpr hxy.symm
  have hdisjoint : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have hxz :
        G.Adj x z :=
      (G.mem_neighborFinset x z).mp
        (Finset.mem_of_mem_erase hzA)
    have hyz :
        G.Adj y z :=
      (G.mem_neighborFinset y z).mp
        (Finset.mem_of_mem_erase hzB)
    exact (hneighborhood x y z hxy hxz) hyz
  change (A ∪ B).card = _
  rw [Finset.card_union_of_disjoint hdisjoint, hAcard, hBcard]
  omega

/--
If a surviving two-vertex component is bounded by a rigid host edge, every
`K_{1,1}` structure cut that creates it uses at least `d` copies.
-/
theorem starOne_cut_size_of_rigid_two_vertex_component
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hdegree : ∀ z, G.degree z = d)
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hrigid : EveryEdgeHasRigidBoundaryWitness G)
    (F : StructureFamily G (star 1))
    (x y : F.RemainingVertex)
    (hxy : F.remainingGraph.Adj x y)
    (hcomponent :
      ∀ z : F.RemainingVertex,
        F.remainingGraph.Reachable x z →
          z = x ∨ z = y) :
    d ≤ F.size := by
  classical
  let B := edgeBoundaryFinset G x.1 y.1
  have hxyHost : G.Adj x.1 y.1 :=
    SimpleGraph.induce_adj.mp hxy
  have hdpos : 0 < d := by
    simpa [hdegree x.1] using hxyHost.degree_pos_left
  have hBcard : B.card = 2 * d - 2 :=
    card_edgeBoundaryFinset
      G d hdegree hneighborhood hxyHost
  have hBremoved :
      (B : Set V) ⊆ F.removedVertices := by
    intro z hzB
    change z ∈ edgeBoundaryFinset G x.1 y.1 at hzB
    rcases Finset.mem_union.mp hzB with hzX | hzY
    · have hzNeY : z ≠ y.1 :=
        Finset.ne_of_mem_erase hzX
      have hxz : G.Adj x.1 z :=
        (G.mem_neighborFinset x.1 z).mp
          (Finset.mem_of_mem_erase hzX)
      by_contra hzRemoved
      let z' : F.RemainingVertex :=
        ⟨z, Set.mem_compl hzRemoved⟩
      have hzCases :=
        hcomponent z'
          (SimpleGraph.induce_adj.mpr hxz).reachable
      rcases hzCases with hzEq | hzEq
      · exact hxz.ne (congrArg Subtype.val hzEq).symm
      · exact hzNeY (congrArg Subtype.val hzEq)
    · have hzNeX : z ≠ x.1 :=
        Finset.ne_of_mem_erase hzY
      have hyz : G.Adj y.1 z :=
        (G.mem_neighborFinset y.1 z).mp
          (Finset.mem_of_mem_erase hzY)
      by_contra hzRemoved
      let z' : F.RemainingVertex :=
        ⟨z, Set.mem_compl hzRemoved⟩
      have hzCases :=
        hcomponent z'
          (hxy.reachable.trans
            (SimpleGraph.induce_adj.mpr hyz).reachable)
      rcases hzCases with hzEq | hzEq
      · exact hzNeX (congrArg Subtype.val hzEq)
      · exact hyz.ne (congrArg Subtype.val hzEq).symm
  obtain ⟨u, hxu, huNeY, huRigid⟩ :=
    hrigid x.1 y.1 hxyHost
  have huB : u ∈ B := by
    apply Finset.mem_union_left
    exact Finset.mem_erase.mpr
      ⟨huNeY, (G.mem_neighborFinset x.1 u).mpr hxu⟩
  have huRemoved : u ∈ F.removedVertices :=
    hBremoved huB
  obtain ⟨S, hSF, huS⟩ := huRemoved
  obtain ⟨w, huw, hwS⟩ :=
    exists_other_vertex_of_starOne_copy
      G S (F.isCopy S hSF) u huS
  have hwRemoved : w ∈ F.removedVertices :=
    ⟨S, hSF, hwS⟩
  have hwNotB : w ∉ B := by
    intro hwB
    change w ∈ edgeBoundaryFinset G x.1 y.1 at hwB
    rcases Finset.mem_union.mp hwB with hwX | hwY
    · have hxw : G.Adj x.1 w :=
        (G.mem_neighborFinset x.1 w).mp
          (Finset.mem_of_mem_erase hwX)
      exact (hneighborhood x.1 u w hxu hxw) huw
    · have hwNeX : w ≠ x.1 :=
        Finset.ne_of_mem_erase hwY
      have hyw : G.Adj y.1 w :=
        (G.mem_neighborFinset y.1 w).mp
          (Finset.mem_of_mem_erase hwY)
      exact (huRigid w hyw hwNeX) huw
  have hinsertSubset :
      ((insert w B : Finset V) : Set V) ⊆
        F.removedVertices := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzB
    · exact hwRemoved
    · exact hBremoved hzB
  obtain ⟨hremovedFinite, hremovedCard⟩ :=
    F.removedVertices_ncard_le
  have hlarge :
      2 * d - 1 ≤ F.removedVertices.ncard := by
    calc
      2 * d - 1 =
          (insert w B).card := by
        rw [Finset.card_insert_of_notMem hwNotB, hBcard]
        omega
      _ = (((insert w B : Finset V) : Set V)).ncard := by
        exact (Set.ncard_coe_finset (insert w B)).symm
      _ ≤ F.removedVertices.ncard :=
        Set.ncard_le_ncard hinsertSubset hremovedFinite
  have hupper : F.removedVertices.ncard ≤ 2 * F.size := by
    have hstarCard :
        Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by simp
    rw [hstarCard] at hremovedCard
    exact hremovedCard
  omega

end TopoProof
