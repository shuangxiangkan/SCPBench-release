import Prover.Certificates.BoundaryCover
import Prover.Connectivity.Basic
import Prover.Structures.Star

open scoped SimpleGraph

namespace TopoProof

universe u

variable {V : Type u}

/--
Every regular graph of degree at least two admits an edge-copy boundary cover
around any anchor: center one edge at each neighbor and choose its other
endpoint away from the anchor.
-/
theorem edgeIndexedBoundaryCover_of_regular_degree
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (count : ℕ) (hcount : 2 ≤ count)
    (hdegree : ∀ x, G.degree x = count)
    (anchor : V) :
    Nonempty
      (IndexedBoundaryCoverCertificate
        G (star 1) anchor count) := by
  classical
  let neighbors :
      Fin count ≃ ↥(G.neighborFinset anchor) :=
    (finCongr (hdegree anchor).symm).trans
      (G.neighborFinset anchor).equivFin.symm
  have other_nonempty :
      ∀ y : ↥(G.neighborFinset anchor),
        (G.neighborFinset y.1).erase anchor ≠ ∅ := by
    intro y hempty
    have hcard :
        ((G.neighborFinset y.1).erase anchor).card = count - 1 := by
      rw [Finset.card_erase_of_mem]
      · exact congrArg (fun value => value - 1) (hdegree y.1)
      · exact
          (G.mem_neighborFinset y.1 anchor).mpr
            ((G.mem_neighborFinset anchor y.1).mp y.2).symm
    rw [hempty] at hcard
    simp at hcard
    omega
  let other :
      (y : ↥(G.neighborFinset anchor)) →
        ↥((G.neighborFinset y.1).erase anchor) :=
    fun y =>
      ⟨Classical.choose
          (Finset.nonempty_iff_ne_empty.mpr (other_nonempty y)),
        Classical.choose_spec
          (Finset.nonempty_iff_ne_empty.mpr (other_nonempty y))⟩
  let copy : Fin count → (star 1).Copy G := fun i =>
    starCopy (neighbors i).1
      { toFun := fun _ => (other (neighbors i)).1
        inj' := fun a b _ => Subsingleton.elim a b }
      (fun _ =>
        (G.mem_neighborFinset (neighbors i).1
          (other (neighbors i)).1).mp
            (Finset.mem_of_mem_erase (other (neighbors i)).2))
  refine ⟨{
    copy := copy
    anchorAvoided := ?_
    coversBoundary := ?_
  }⟩
  · intro i w
    rcases w with center | leaf
    · have hcenter : center = 0 := Fin.eq_zero center
      subst center
      change (neighbors i).1 ≠ anchor
      exact
        ((G.mem_neighborFinset anchor (neighbors i).1).mp
          (neighbors i).2).ne'
    · have hleaf : leaf = 0 := Fin.eq_zero leaf
      subst leaf
      change (other (neighbors i)).1 ≠ anchor
      exact Finset.ne_of_mem_erase (other (neighbors i)).2
  · intro x hx
    let y : ↥(G.neighborFinset anchor) :=
      ⟨x, (G.mem_neighborFinset anchor x).mpr hx⟩
    refine ⟨neighbors.symm y, starCenter 1, ?_⟩
    change (neighbors (neighbors.symm y)).1 = x
    rw [neighbors.apply_symm_apply]

/-- The regular-degree edge cover yields the upper bound `κ(G;K11) ≤ d`. -/
theorem edgeStructureConnectivity_upper_of_regular_degree
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (count : ℕ) (hcount : 2 ≤ count)
    (hdegree : ∀ x, G.degree x = count)
    (anchor : V) :
    structureConnectivity G (star 1) ≤ (count : ℕ∞) := by
  obtain ⟨certificate⟩ :=
    edgeIndexedBoundaryCover_of_regular_degree
      G count hcount hdegree anchor
  obtain ⟨F, hcut, hsize⟩ := certificate.exists_cut
  exact structureConnectivity_le_of_cut_size_le F hcut hsize

end TopoProof
