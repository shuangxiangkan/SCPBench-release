import Prover.Certificates.FiniteUnion
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

open Set
open scoped SimpleGraph BigOperators

namespace TopoProof

universe u

variable {V : Type u}

/-- A vertex together with all of its neighbors. -/
def closedNeighborhoodFinset
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  insert x (G.neighborFinset x)

@[simp]
theorem mem_closedNeighborhoodFinset_iff
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} :
    y ∈ closedNeighborhoodFinset G x ↔ y = x ∨ G.Adj x y := by
  simp [closedNeighborhoodFinset]

@[simp]
theorem card_closedNeighborhoodFinset
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (closedNeighborhoodFinset G x).card = G.degree x + 1 := by
  rw [
    closedNeighborhoodFinset,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
  ]
  rfl

/--
Independent neighborhoods and at most two common neighbors imply that
closed neighborhoods of distinct vertices overlap in at most two vertices.
-/
theorem closedNeighborhoodFinset_inter_card_le_two
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hcommon :
      ∀ x y : V, x ≠ y →
        Fintype.card (G.commonNeighbors x y) ≤ 2)
    {x y : V} (hxy : x ≠ y) :
    (closedNeighborhoodFinset G x ∩
      closedNeighborhoodFinset G y).card ≤ 2 := by
  classical
  by_cases hadj : G.Adj x y
  · calc
      (closedNeighborhoodFinset G x ∩
          closedNeighborhoodFinset G y).card ≤
          ({x, y} : Finset V).card := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_inter] at hz
        rw [mem_closedNeighborhoodFinset_iff] at hz
        rw [mem_closedNeighborhoodFinset_iff] at hz
        rcases hz.1 with rfl | hxz
        · simp
        rcases hz.2 with rfl | hyz
        · simp
        exact False.elim ((hneighborhood x y z hadj hxz) hyz)
      _ ≤ 2 := by
        simpa using Finset.card_insert_le x ({y} : Finset V)
  · let C : Finset V := (G.commonNeighbors x y).toFinset
    calc
      (closedNeighborhoodFinset G x ∩
          closedNeighborhoodFinset G y).card ≤ C.card := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_inter] at hz
        rw [mem_closedNeighborhoodFinset_iff] at hz
        rw [mem_closedNeighborhoodFinset_iff] at hz
        apply Set.mem_toFinset.mpr
        rcases hz.1 with rfl | hxz
        · rcases hz.2 with hxy' | hyx
          · exact False.elim (hxy hxy')
          · exact False.elim (hadj hyx.symm)
        · rcases hz.2 with rfl | hyz
          · exact False.elim (hadj hxz)
          · exact ⟨hxz, hyz⟩
      _ = Fintype.card (G.commonNeighbors x y) := by
        exact Set.toFinset_card _
      _ ≤ 2 := hcommon x y hxy

/--
Adjacent vertices in a triangle-free graph have exactly their two endpoints
in the intersection of their closed neighborhoods.
-/
theorem closedNeighborhoodFinset_inter_card_eq_two_of_adj
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hcommon :
      ∀ x y : V, x ≠ y →
        Fintype.card (G.commonNeighbors x y) ≤ 2)
    {x y : V} (hxy : G.Adj x y) :
    (closedNeighborhoodFinset G x ∩
      closedNeighborhoodFinset G y).card = 2 := by
  classical
  have hupper :
      (closedNeighborhoodFinset G x ∩
        closedNeighborhoodFinset G y).card ≤ 2 :=
    closedNeighborhoodFinset_inter_card_le_two
      G hneighborhood hcommon hxy.ne
  have hpair :
      ({x, y} : Finset V) ⊆
        closedNeighborhoodFinset G x ∩
          closedNeighborhoodFinset G y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [Finset.mem_inter]
      constructor
      · simp
      · exact (mem_closedNeighborhoodFinset_iff G).mpr
          (Or.inr hxy.symm)
    · rw [Finset.mem_inter]
      constructor
      · exact (mem_closedNeighborhoodFinset_iff G).mpr
          (Or.inr hxy)
      · simp
  have hlower :
      2 ≤
        (closedNeighborhoodFinset G x ∩
          closedNeighborhoodFinset G y).card := by
    calc
      2 = ({x, y} : Finset V).card := by simp [hxy.ne]
      _ ≤
          (closedNeighborhoodFinset G x ∩
            closedNeighborhoodFinset G y).card :=
        Finset.card_le_card hpair
  omega

/--
The union of the closed neighborhoods along a three-vertex path has at
least `3m - 2` vertices. The extra unit beyond pairwise Bonferroni counting
comes from the middle vertex, which belongs to all three closed
neighborhoods.
-/
theorem three_mul_sub_two_le_closedNeighborhood_path_union
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hdegree : ∀ x : V, G.degree x = m)
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hcommon :
      ∀ x y : V, x ≠ y →
        Fintype.card (G.commonNeighbors x y) ≤ 2)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) :
    3 * m - 2 ≤
      ((closedNeighborhoodFinset G a ∪
          closedNeighborhoodFinset G b) ∪
        closedNeighborhoodFinset G c).card := by
  classical
  let A := closedNeighborhoodFinset G a
  let B := closedNeighborhoodFinset G b
  let C := closedNeighborhoodFinset G c
  have hABinter : (A ∩ B).card = 2 := by
    exact
      closedNeighborhoodFinset_inter_card_eq_two_of_adj
        G hneighborhood hcommon hab
  have hABcard : (A ∪ B).card = 2 * m := by
    have hunion := Finset.card_union_add_card_inter A B
    have hA : A.card = m + 1 := by
      simp [A, hdegree]
    have hB : B.card = m + 1 := by
      simp [B, hdegree]
    omega
  have hAC : (A ∩ C).card ≤ 2 := by
    exact
      closedNeighborhoodFinset_inter_card_le_two
        G hneighborhood hcommon hac
  have hBC : (B ∩ C).card = 2 := by
    exact
      closedNeighborhoodFinset_inter_card_eq_two_of_adj
        G hneighborhood hcommon hbc
  have hbTriple : b ∈ (A ∩ C) ∩ (B ∩ C) := by
    simp [A, B, C, hab, hbc.symm]
  have htriplePositive : 1 ≤ ((A ∩ C) ∩ (B ∩ C)).card :=
    Finset.one_le_card.mpr ⟨b, hbTriple⟩
  have hpairsUnion : ((A ∩ C) ∪ (B ∩ C)).card ≤ 3 := by
    have hunion :=
      Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
    omega
  have hdistrib :
      (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hABCinter : ((A ∪ B) ∩ C).card ≤ 3 := by
    rw [hdistrib]
    exact hpairsUnion
  have hC : C.card = m + 1 := by
    simp [C, hdegree]
  have hunion := Finset.card_union_add_card_inter (A ∪ B) C
  change 3 * m - 2 ≤ ((A ∪ B) ∪ C).card
  omega

/--
Every connected finite vertex set with at least three vertices in a
triangle-free graph contains a three-vertex path.
-/
theorem exists_path_triple_of_connected_finset
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (C : Finset V)
    (hconnected : (SimpleGraph.induce (C : Set V) G).Connected)
    (hthree : 3 ≤ C.card) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C,
      G.Adj a b ∧ G.Adj b c ∧ a ≠ c := by
  classical
  have htwoLt : 2 < C.card := by omega
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ :=
    Finset.two_lt_card.mp htwoLt
  let u' : ↥(C : Set V) := ⟨u, hu⟩
  let v' : ↥(C : Set V) := ⟨v, hv⟩
  let w' : ↥(C : Set V) := ⟨w, hw⟩
  let K := SimpleGraph.induce (C : Set V) G
  have hpair :
      ∃ p q : ↥(C : Set V), p ≠ q ∧ ¬K.Adj p q := by
    by_cases huvAdj : K.Adj u' v'
    · by_cases hvwAdj : K.Adj v' w'
      · refine ⟨u', w', ?_, ?_⟩
        · intro h
          exact huw (congrArg Subtype.val h)
        · intro huwAdj
          exact
            (hneighborhood v u w
              (SimpleGraph.induce_adj.mp huvAdj).symm
              (SimpleGraph.induce_adj.mp hvwAdj))
              (SimpleGraph.induce_adj.mp huwAdj)
      · exact ⟨v', w', fun h => hvw (congrArg Subtype.val h), hvwAdj⟩
    · exact ⟨u', v', fun h => huv (congrArg Subtype.val h), huvAdj⟩
  obtain ⟨p, q, hpq, hpqNotAdj⟩ := hpair
  obtain ⟨walk, hpath⟩ := (hconnected p q).exists_isPath
  have hlength : 2 ≤ walk.length := by
    by_contra h
    have hle : walk.length ≤ 1 := by omega
    by_cases hlen : walk.length = 0
    · apply hpq
      have hend := walk.getVert_length
      simpa [hlen] using hend
    · have hone : walk.length = 1 := by omega
      apply hpqNotAdj
      change (SimpleGraph.induce (C : Set V) G).Adj p q
      have hadj :=
        walk.adj_getVert_succ (i := 0) (by omega)
      have hend : walk.getVert 1 = q := by
        rw [← hone]
        exact walk.getVert_length
      simpa only [SimpleGraph.Walk.getVert_zero, hend] using hadj
  let a := (walk.getVert 0).1
  let b := (walk.getVert 1).1
  let c := (walk.getVert 2).1
  refine ⟨a, (walk.getVert 0).2, b, (walk.getVert 1).2,
    c, (walk.getVert 2).2, ?_, ?_, ?_⟩
  · exact
      SimpleGraph.induce_adj.mp
        (walk.adj_getVert_succ (i := 0) (by omega))
  · exact
      SimpleGraph.induce_adj.mp
        (walk.adj_getVert_succ (i := 1) (by omega))
  · intro hac
    have hindices :
        (0 : ℕ) = 2 := by
      apply hpath.getVert_injOn
      · simp
      · simpa only [Set.mem_setOf_eq] using hlength
      · exact Subtype.ext hac
    omega

/-- External vertex boundary computed from closed neighborhoods. -/
def vertexBoundaryFinset
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : Finset V :=
  C.biUnion (closedNeighborhoodFinset G) \ C

theorem subset_biUnion_closedNeighborhoodFinset
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) :
    C ⊆ C.biUnion (closedNeighborhoodFinset G) := by
  intro x hx
  apply Finset.mem_biUnion.mpr
  exact ⟨x, hx, by simp⟩

/--
For an `m`-regular finite graph with the local intersection properties
above, a set of between `2` and `m - 1` vertices has boundary plus size at
least `2m`.
-/
theorem two_mul_le_vertexBoundaryFinset_add_card
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hdegree : ∀ x : V, G.degree x = m)
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hcommon :
      ∀ x y : V, x ≠ y →
        Fintype.card (G.commonNeighbors x y) ≤ 2)
    (C : Finset V)
    (hlower : 2 ≤ C.card) (hupper : C.card ≤ m - 1) :
    2 * m ≤ (vertexBoundaryFinset G C).card + C.card := by
  classical
  let U := C.biUnion (closedNeighborhoodFinset G)
  have hunion :=
    card_mul_le_card_biUnion_add_pair_overlap
      C (closedNeighborhoodFinset G) (m + 1) 2
      (by
        intro x _
        simp [hdegree x])
      (by
        intro x _ y _ hxy
        exact
          closedNeighborhoodFinset_inter_card_le_two
            G hneighborhood hcommon hxy)
  have hboundary :
      (vertexBoundaryFinset G C).card + C.card = U.card := by
    exact Finset.card_sdiff_add_card_eq_card
      (subset_biUnion_closedNeighborhoodFinset G C)
  have hchoose :
      2 * Nat.choose C.card 2 = C.card * (C.card - 1) := by
    rw [
      Nat.choose_two_right,
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self C.card),
    ]
  dsimp [U] at hboundary
  rw [← hboundary] at hunion
  rw [hchoose] at hunion
  have hk_m : C.card ≤ m := by omega
  have hk_decomp : C.card = 2 + (C.card - 2) := by omega
  have hk_pred : C.card = (C.card - 1) + 1 := by omega
  have hm_decomp : m = C.card + (m - C.card) := by omega
  have hpoly :
      2 * m + C.card * (C.card - 1) ≤
        C.card * m + C.card := by
    nlinarith [Nat.zero_le ((C.card - 2) * (m - C.card))]
  nlinarith

/--
A three-vertex path in an `m`-regular graph with the local intersection
properties above has external boundary at least `3m - 5`.
-/
theorem three_mul_sub_five_le_vertexBoundaryFinset_path
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hdegree : ∀ x : V, G.degree x = m)
    (hneighborhood :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (hcommon :
      ∀ x y : V, x ≠ y →
        Fintype.card (G.commonNeighbors x y) ≤ 2)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : a ≠ c) :
    3 * m - 5 ≤
      (vertexBoundaryFinset G {a, b, c}).card := by
  classical
  let P : Finset V := {a, b, c}
  let U : Finset V :=
    (closedNeighborhoodFinset G a ∪
      closedNeighborhoodFinset G b) ∪
        closedNeighborhoodFinset G c
  have hPcard : P.card = 3 := by
    have habne : a ≠ b := hab.ne
    have hbcne : b ≠ c := hbc.ne
    simp [P, habne, hbcne, hac]
  have hU :
      P.biUnion (closedNeighborhoodFinset G) = U := by
    ext x
    simp [P, U, or_assoc, or_left_comm]
  have hboundary :
      (vertexBoundaryFinset G P).card + P.card = U.card := by
    rw [vertexBoundaryFinset, hU]
    exact
      Finset.card_sdiff_add_card_eq_card
        (by
          rw [← hU]
          exact subset_biUnion_closedNeighborhoodFinset G P)
  have hlower :
      3 * m - 2 ≤ U.card := by
    exact
      three_mul_sub_two_le_closedNeighborhood_path_union
        G m hdegree hneighborhood hcommon hab hbc hac
  simpa only [P] using (show
    3 * m - 5 ≤ (vertexBoundaryFinset G P).card by omega)

end TopoProof
