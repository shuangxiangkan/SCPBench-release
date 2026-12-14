import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

open Set
open scoped SimpleGraph

namespace TopoProof

universe u

/-- The vertex set of the connected component containing `x`. -/
def reachableComponent
    {V : Type u} (G : SimpleGraph V) (x : V) : Set V :=
  {y | G.Reachable x y}

@[simp]
theorem mem_reachableComponent_iff
    {V : Type u} {G : SimpleGraph V} {x y : V} :
    y ∈ reachableComponent G x ↔ G.Reachable x y :=
  Iff.rfl

@[simp]
theorem self_mem_reachableComponent
    {V : Type u} (G : SimpleGraph V) (x : V) :
    x ∈ reachableComponent G x :=
  SimpleGraph.Reachable.rfl

/-- Reachability from `x` is the support of the quotient connected component. -/
theorem reachableComponent_eq_connectedComponent_supp
    {V : Type u} (G : SimpleGraph V) (x : V) :
    reachableComponent G x =
      (G.connectedComponentMk x).supp := by
  ext y
  simp only [
    reachableComponent,
    Set.mem_setOf_eq,
    SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq,
  ]
  exact SimpleGraph.reachable_comm

/-- The graph induced by one reachability component is connected. -/
theorem reachableComponent_connected
    {V : Type u} (G : SimpleGraph V) (x : V) :
    (SimpleGraph.induce (reachableComponent G x) G).Connected := by
  rw [reachableComponent_eq_connectedComponent_supp]
  exact
    (G.connectedComponentMk x).connected_toSimpleGraph

/--
A compact witness for a component with at most two vertices. Stating the
witness through reachability avoids choosing a connected-component quotient.
-/
structure AtMostTwoComponentWitness
    {V : Type u} (G : SimpleGraph V) where
  anchor : V
  componentCard : (reachableComponent G anchor).ncard ≤ 2

/-- Reachability preserves membership in every adjacency-closed vertex set. -/
theorem mem_of_reachable_adj_closed
    {V : Type u} {G : SimpleGraph V}
    {S : Set V} {x z : V}
    (hx : x ∈ S)
    (hclosed : ∀ u, u ∈ S → ∀ v, G.Adj u v → v ∈ S)
    (hreach : G.Reachable x z) :
    z ∈ S := by
  let rec follow {u v : V}
      (hu : u ∈ S) (walk : G.Walk u v) : v ∈ S :=
    match walk with
    | .nil => hu
    | .cons hadj rest =>
        follow (hclosed _ hu _ hadj) rest
  exact hreach.elim (fun walk => follow hx walk)

/-- An isolated vertex supplies an at-most-two-component witness. -/
def AtMostTwoComponentWitness.ofIsolated
    {V : Type u} [Fintype V]
    {G : SimpleGraph V} (x : V)
    (hisolated : ∀ y : V, ¬G.Adj x y) :
    AtMostTwoComponentWitness G where
  anchor := x
  componentCard := by
    have hsubset :
        reachableComponent G x ⊆ ({x} : Set V) := by
      intro z hz
      exact
        mem_of_reachable_adj_closed
          (Set.mem_singleton x)
          (by
            intro u hu v huv
            have hux : u = x := Set.mem_singleton_iff.mp hu
            subst u
            exact False.elim (hisolated v huv))
          hz
    calc
      (reachableComponent G x).ncard ≤ ({x} : Set V).ncard :=
        Set.ncard_le_ncard hsubset (Set.toFinite ({x} : Set V))
      _ ≤ 2 := by simp

/--
Two vertices forming an adjacency-closed set supply an at-most-two-component
witness.
-/
def AtMostTwoComponentWitness.ofClosedPair
    {V : Type u} [Fintype V]
    {G : SimpleGraph V} (x y : V)
    (hclosed :
      ∀ u, u ∈ ({x, y} : Set V) →
        ∀ v, G.Adj u v → v ∈ ({x, y} : Set V)) :
    AtMostTwoComponentWitness G where
  anchor := x
  componentCard := by
    have hsubset :
        reachableComponent G x ⊆ ({x, y} : Set V) := by
      intro z hz
      exact
        mem_of_reachable_adj_closed
          (Set.mem_insert x {y}) hclosed hz
    calc
      (reachableComponent G x).ncard ≤ ({x, y} : Set V).ncard :=
        Set.ncard_le_ncard hsubset (Set.toFinite ({x, y} : Set V))
      _ ≤ 2 := by
        by_cases hxy : x = y
        · subst y
          simp
        · rw [Set.ncard_pair hxy]

/--
A component of size at most two is either an isolated vertex or exactly one
edge. In the edge case every vertex reachable from the anchor is one of the
two endpoints.
-/
theorem isolated_or_edge_of_reachableComponent_ncard_le_two
    {V : Type u} [Fintype V]
    (G : SimpleGraph V) (x : V)
    (hcard : (reachableComponent G x).ncard ≤ 2) :
    (∀ y : V, ¬G.Adj x y) ∨
      ∃ y : V, G.Adj x y ∧
        ∀ z : V, G.Reachable x z → z = x ∨ z = y := by
  classical
  by_cases hisolated : ∀ y : V, ¬G.Adj x y
  · exact Or.inl hisolated
  · right
    push Not at hisolated
    obtain ⟨y, hxy⟩ := hisolated
    have hpairSubset :
        ({x, y} : Set V) ⊆ reachableComponent G x := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · exact hz ▸ SimpleGraph.Reachable.rfl
      · exact hz ▸ hxy.reachable
    have hpairCard : ({x, y} : Set V).ncard = 2 :=
      Set.ncard_pair hxy.ne
    have heq :
        ({x, y} : Set V) = reachableComponent G x := by
      apply Set.eq_of_subset_of_ncard_le hpairSubset
      rw [hpairCard]
      exact hcard
    refine ⟨y, hxy, ?_⟩
    intro z hz
    have hzPair : z ∈ ({x, y} : Set V) := by
      rw [heq]
      exact hz
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hzPair

end TopoProof
