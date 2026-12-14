import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace TopoProof

universe u

variable {V : Type u}

/--
Two copies of `G`, indexed by a Boolean tag, joined by the perfect matching
specified by the equivalence `cross`.
-/
def recursiveInterconnect
    (G : SimpleGraph V) (cross : V ≃ V) :
    SimpleGraph (Bool × V) where
  Adj x y :=
    (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
    (x.1 = false ∧ y.1 = true ∧ cross x.2 = y.2) ∨
    (x.1 = true ∧ y.1 = false ∧ cross y.2 = x.2)
  symm := by
    constructor
    intro x y h
    rcases h with h | h | h
    · exact Or.inl ⟨h.1.symm, G.symm.symm _ _ h.2⟩
    · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
  loopless := by
    constructor
    intro x h
    rcases h with h | h | h
    · exact G.loopless.irrefl x.2 h.2
    · exact Bool.false_ne_true (h.1.symm.trans h.2.1)
    · exact Bool.false_ne_true (h.2.1.symm.trans h.1)

instance recursiveInterconnect.instDecidableAdj
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {cross : V ≃ V} :
    DecidableRel (recursiveInterconnect G cross).Adj := by
  intro x y
  change Decidable (
    (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
    (x.1 = false ∧ y.1 = true ∧ cross x.2 = y.2) ∨
    (x.1 = true ∧ y.1 = false ∧ cross y.2 = x.2))
  infer_instance

@[simp]
theorem recursiveInterconnect_adj_same
    (G : SimpleGraph V) (cross : V ≃ V)
    (tag : Bool) (x y : V) :
    (recursiveInterconnect G cross).Adj (tag, x) (tag, y) ↔
      G.Adj x y := by
  cases tag <;> simp [recursiveInterconnect]

@[simp]
theorem recursiveInterconnect_adj_false_true
    (G : SimpleGraph V) (cross : V ≃ V)
    (x y : V) :
    (recursiveInterconnect G cross).Adj (false, x) (true, y) ↔
      cross x = y := by
  simp [recursiveInterconnect]

@[simp]
theorem recursiveInterconnect_adj_true_false
    (G : SimpleGraph V) (cross : V ≃ V)
    (x y : V) :
    (recursiveInterconnect G cross).Adj (true, x) (false, y) ↔
      cross y = x := by
  simp [recursiveInterconnect]

/-- The unique matching partner of a vertex in a recursive interconnection. -/
def recursiveCrossMate (cross : V ≃ V) : Bool × V → Bool × V
  | (false, x) => (true, cross x)
  | (true, x) => (false, cross.symm x)

/-- Embed one tagged component into the recursive vertex type. -/
def recursiveInterconnectVertexEmbedding (tag : Bool) : V ↪ Bool × V where
  toFun x := (tag, x)
  inj' := by
    intro x y h
    exact congrArg Prod.snd h

@[simp]
theorem recursiveCrossMate_involutive
    (cross : V ≃ V) (x : Bool × V) :
    recursiveCrossMate cross (recursiveCrossMate cross x) = x := by
  rcases x with ⟨tag, x⟩
  cases tag <;> simp [recursiveCrossMate]

@[simp]
theorem recursiveCrossMate_ne
    (cross : V ≃ V) (x : Bool × V) :
    recursiveCrossMate cross x ≠ x := by
  rcases x with ⟨tag, x⟩
  cases tag <;> simp [recursiveCrossMate]

@[simp]
theorem recursiveInterconnect_adj_crossMate
    (G : SimpleGraph V) (cross : V ≃ V) (x : Bool × V) :
    (recursiveInterconnect G cross).Adj x
      (recursiveCrossMate cross x) := by
  rcases x with ⟨tag, x⟩
  cases tag <;> simp [recursiveCrossMate]

/--
Between distinct copies, adjacency is exactly adjacency to the matching mate.
-/
theorem recursiveInterconnect_cross_adj_iff
    (G : SimpleGraph V) (cross : V ≃ V)
    (x y : Bool × V) (htags : x.1 ≠ y.1) :
    (recursiveInterconnect G cross).Adj x y ↔
      y = recursiveCrossMate cross x := by
  rcases x with ⟨xTag, x⟩
  rcases y with ⟨yTag, y⟩
  cases xTag <;> cases yTag <;>
    simp_all [recursiveCrossMate, eq_comm]
  constructor
  · intro h
    exact cross.apply_eq_iff_eq_symm_apply.mp h.symm
  · intro h
    exact (cross.apply_eq_iff_eq_symm_apply.mpr h).symm

/-- A vertex has its internal neighbors and exactly one matching neighbor. -/
theorem recursiveInterconnect_neighborFinset
    [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cross : V ≃ V)
    (tag : Bool) (x : V) :
    (recursiveInterconnect G cross).neighborFinset (tag, x) =
      insert (recursiveCrossMate cross (tag, x))
        ((G.neighborFinset x).map
          (recursiveInterconnectVertexEmbedding tag)) := by
  classical
  ext y
  rcases y with ⟨otherTag, y⟩
  cases tag <;> cases otherTag <;>
    simp [recursiveCrossMate, recursiveInterconnectVertexEmbedding, eq_comm]
  constructor
  · intro h
    exact (cross.eq_symm_apply).mpr h.symm
  · intro h
    exact ((cross.eq_symm_apply).mp h).symm

/-- Recursive perfect-matching interconnection increases every degree by one. -/
theorem recursiveInterconnect_degree
    [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cross : V ≃ V)
    (tag : Bool) (x : V) :
    (recursiveInterconnect G cross).degree (tag, x) =
      G.degree x + 1 := by
  classical
  change
    ((recursiveInterconnect G cross).neighborFinset (tag, x)).card =
      (G.neighborFinset x).card + 1
  rw [recursiveInterconnect_neighborFinset]
  rw [Finset.card_insert_of_notMem]
  · simp
  · cases tag <;>
      simp [recursiveCrossMate, recursiveInterconnectVertexEmbedding]

/--
If every neighborhood of `G` is independent, the same is true after joining
two copies by an arbitrary perfect matching.
-/
theorem recursiveInterconnect_neighbors_not_adj
    (G : SimpleGraph V) (cross : V ≃ V)
    (hG :
      ∀ x y z : V, G.Adj x y → G.Adj x z → ¬G.Adj y z) :
    ∀ x y z : Bool × V,
      (recursiveInterconnect G cross).Adj x y →
      (recursiveInterconnect G cross).Adj x z →
      ¬(recursiveInterconnect G cross).Adj y z := by
  rintro ⟨xTag, x⟩ ⟨yTag, y⟩ ⟨zTag, z⟩ hxy hxz hyz
  cases xTag <;> cases yTag <;> cases zTag <;>
    simp only [
      recursiveInterconnect_adj_same,
      recursiveInterconnect_adj_false_true,
      recursiveInterconnect_adj_true_false
    ] at hxy hxz hyz <;>
    aesop

/--
If distinct vertices of `G` have at most two common neighbors, the same is
true after joining two copies by an arbitrary perfect matching.
-/
theorem recursiveInterconnect_commonNeighbors_card_le_two
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cross : V ≃ V)
    (hG :
      ∀ x y : V, x ≠ y →
        Fintype.card (G.commonNeighbors x y) ≤ 2) :
    ∀ x y : Bool × V, x ≠ y →
      Fintype.card
        ((recursiveInterconnect G cross).commonNeighbors x y) ≤ 2 := by
  classical
  let H := recursiveInterconnect G cross
  have same_tag_common
      (tag : Bool) (x y : V) (hxy : x ≠ y)
      (z : H.commonNeighbors (tag, x) (tag, y)) :
      z.1.1 = tag ∧ G.Adj x z.1.2 ∧ G.Adj y z.1.2 := by
    rcases z with ⟨⟨otherTag, z⟩, hz⟩
    change
      (recursiveInterconnect G cross).Adj
          (tag, x) (otherTag, z) ∧
        (recursiveInterconnect G cross).Adj
          (tag, y) (otherTag, z) at hz
    cases tag <;> cases otherTag
    · exact ⟨rfl,
        (recursiveInterconnect_adj_same G cross false x z).mp hz.1,
        (recursiveInterconnect_adj_same G cross false y z).mp hz.2⟩
    · have hxz :=
        (recursiveInterconnect_adj_false_true G cross x z).mp hz.1
      have hyz :=
        (recursiveInterconnect_adj_false_true G cross y z).mp hz.2
      exact False.elim <| hxy <| cross.injective <| hxz.trans hyz.symm
    · have hzx :=
        (recursiveInterconnect_adj_true_false G cross x z).mp hz.1
      have hzy :=
        (recursiveInterconnect_adj_true_false G cross y z).mp hz.2
      exact False.elim <| hxy <| hzx.symm.trans hzy
    · exact ⟨rfl,
        (recursiveInterconnect_adj_same G cross true x z).mp hz.1,
        (recursiveInterconnect_adj_same G cross true y z).mp hz.2⟩
  rintro ⟨xTag, x⟩ ⟨yTag, y⟩ hxy
  by_cases htags : xTag = yTag
  · subst yTag
    have htails : x ≠ y := by
      intro h
      apply hxy
      simp [h]
    let f :
        H.commonNeighbors (xTag, x) (xTag, y) ↪
          G.commonNeighbors x y :=
      { toFun := fun z =>
          ⟨z.1.2, (same_tag_common xTag x y htails z).2⟩
        inj' := by
          intro z w hzw
          apply Subtype.ext
          apply Prod.ext
          · exact
              (same_tag_common xTag x y htails z).1.trans
                (same_tag_common xTag x y htails w).1.symm
          · exact congrArg Subtype.val hzw }
    exact
      (Fintype.card_le_of_injective f f.injective).trans
        (hG x y htails)
  · let f :
        H.commonNeighbors (xTag, x) (yTag, y) ↪ Bool :=
      { toFun := fun z => z.1.1
        inj' := by
          intro z w hzw
          rcases z with ⟨⟨zTag, z⟩, hz⟩
          rcases w with ⟨⟨wTag, w⟩, hw⟩
          change zTag = wTag at hzw
          subst wTag
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · change
              (recursiveInterconnect G cross).Adj
                  (xTag, x) (zTag, z) ∧
                (recursiveInterconnect G cross).Adj
                  (yTag, y) (zTag, z) at hz
            change
              (recursiveInterconnect G cross).Adj
                  (xTag, x) (zTag, w) ∧
                (recursiveInterconnect G cross).Adj
                  (yTag, y) (zTag, w) at hw
            cases xTag <;> cases yTag
            · exact False.elim (htags rfl)
            · cases zTag
              · simp only [recursiveInterconnect_adj_true_false] at hz hw
                exact cross.injective (hz.2.trans hw.2.symm)
              · simp only [recursiveInterconnect_adj_false_true] at hz hw
                exact hz.1.symm.trans hw.1
            · cases zTag
              · simp only [recursiveInterconnect_adj_true_false] at hz hw
                exact cross.injective (hz.1.trans hw.1.symm)
              · simp only [recursiveInterconnect_adj_false_true] at hz hw
                exact hz.2.symm.trans hw.2
            · exact False.elim (htags rfl) }
    simpa using Fintype.card_le_of_injective f f.injective

/-- The canonical embedding of either component copy. -/
def recursiveInterconnectCopyHom
    (G : SimpleGraph V) (cross : V ≃ V) (tag : Bool) :
    G →g recursiveInterconnect G cross where
  toFun x := (tag, x)
  map_rel' h := (recursiveInterconnect_adj_same G cross tag _ _).mpr h

/--
Joining two preconnected copies by a perfect matching preserves
preconnectedness.
-/
theorem recursiveInterconnect_preconnected
    (G : SimpleGraph V) (cross : V ≃ V)
    (hG : G.Preconnected) :
    (recursiveInterconnect G cross).Preconnected := by
  rintro ⟨xTag, x⟩ ⟨yTag, y⟩
  cases xTag <;> cases yTag
  · exact (hG x y).map
      (recursiveInterconnectCopyHom G cross false)
  · have hcross :
        (recursiveInterconnect G cross).Reachable
          (false, x) (true, cross x) :=
      ⟨SimpleGraph.Walk.cons
        (recursiveInterconnect_adj_crossMate G cross (false, x))
        SimpleGraph.Walk.nil⟩
    exact hcross.trans <|
      (hG (cross x) y).map
        (recursiveInterconnectCopyHom G cross true)
  · have hcross :
        (recursiveInterconnect G cross).Reachable
          (true, x) (false, cross.symm x) :=
      ⟨SimpleGraph.Walk.cons
        (recursiveInterconnect_adj_crossMate G cross (true, x))
        SimpleGraph.Walk.nil⟩
    exact hcross.trans <|
      (hG (cross.symm x) y).map
        (recursiveInterconnectCopyHom G cross false)
  · exact (hG x y).map
      (recursiveInterconnectCopyHom G cross true)

end TopoProof
