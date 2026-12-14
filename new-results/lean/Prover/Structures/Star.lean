import Prover.Structure.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card.Arithmetic

open Set
open scoped BigOperators

namespace TopoProof

/--
The star `K_{1,m}`. The left summand contains its unique center and the right
summand contains its `m` leaves.
-/
def star (m : ℕ) : SimpleGraph (Fin 1 ⊕ Fin m) :=
  completeBipartiteGraph (Fin 1) (Fin m)

/-- The unique center of `K_{1,m}`. -/
def starCenter (m : ℕ) : Fin 1 ⊕ Fin m :=
  Sum.inl 0

/-- A leaf of `K_{1,m}`. -/
def starLeaf {m : ℕ} (i : Fin m) : Fin 1 ⊕ Fin m :=
  Sum.inr i

@[simp]
theorem star_center_leaf_adj {m : ℕ} (i : Fin m) :
    (star m).Adj (starCenter m) (starLeaf i) := by
  simp [star, starCenter, starLeaf]

/--
An explicit copy of `K_{1,m}` from one center and an injectively indexed set
of adjacent leaves in a host graph.
-/
def starCopy {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (center : V) (leaves : Fin m ↪ V)
    (hadj : ∀ i, G.Adj center (leaves i)) :
    (star m).Copy G where
  toHom :=
    { toFun := Sum.elim (fun _ => center) leaves
      map_rel' := by
        rintro (a | i) (b | j) h
        · simp [star] at h
        · exact hadj j
        · exact (hadj i).symm
        · simp [star] at h }
  injective' := by
    rintro (a | i) (b | j) h
    · exact congrArg Sum.inl ((Fin.eq_zero a).trans (Fin.eq_zero b).symm)
    · exact False.elim ((hadj j).ne h)
    · exact False.elim ((hadj i).ne' h)
    · exact congrArg Sum.inr (leaves.injective h)

@[simp]
theorem starCopy_center {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (center : V) (leaves : Fin m ↪ V)
    (hadj : ∀ i, G.Adj center (leaves i)) :
    starCopy center leaves hadj (starCenter m) = center := by
  rfl

@[simp]
theorem starCopy_leaf {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (center : V) (leaves : Fin m ↪ V)
    (hadj : ∀ i, G.Adj center (leaves i)) (i : Fin m) :
    starCopy center leaves hadj (starLeaf i) = leaves i := by
  rfl

/-- A family of `K_{1,2}` copies in a finite host removes at most three vertices per copy. -/
theorem starTwo_removed_card_bound {V : Type*} [Finite V] (G : SimpleGraph V)
    (F : StructureFamily G (star 2)) :
    F.removedVertices.Finite ∧
      F.removedVertices.ncard ≤ 3 * F.size := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  constructor
  · exact Set.toFinite F.removedVertices
  let C : Finset G.Subgraph := F.finite_copies.toFinset
  have hremoved :
      F.removedVertices = ⋃ S ∈ C, S.verts := by
    ext v
    simp [StructureFamily.removedVertices, C]
  have hcopy_card :
      ∀ S ∈ C, S.verts.ncard = 3 := by
    intro S hSC
    have hS : S ∈ F.copies := by
      simpa [C] using hSC
    let e := Classical.choice (F.isCopy S hS)
    rw [← Set.fintypeCard_eq_ncard]
    calc
      Fintype.card S.verts =
          Fintype.card (Fin 1 ⊕ Fin 2) :=
        Fintype.card_congr e.toEquiv.symm
      _ = 3 := by simp
  have hCcard : C.card = F.size := by
    change F.finite_copies.toFinset.card = F.copies.ncard
    exact (Set.ncard_eq_toFinset_card F.copies F.finite_copies).symm
  rw [hremoved]
  calc
    (⋃ S ∈ C, S.verts).ncard ≤
        ∑ S ∈ C, S.verts.ncard :=
      Finset.set_ncard_biUnion_le C _
    _ = ∑ _S ∈ C, 3 := by
      apply Finset.sum_congr rfl
      exact hcopy_card
    _ = 3 * C.card := by simp [Nat.mul_comm]
    _ = 3 * F.size := by rw [hCcard]

end TopoProof
