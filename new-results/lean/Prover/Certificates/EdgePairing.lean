import Prover.Certificates.BoundaryCover
import Prover.Connectivity.Basic
import Prover.Structures.Star

open Set
open scoped SimpleGraph

namespace TopoProof

universe u

variable {V : Type u}

/--
An involutive graph automorphism that pairs every vertex with an adjacent
vertex. Its orbits are graph edges, and corresponding neighborhoods form
four-cycles.
-/
structure EdgePairingSymmetry (G : SimpleGraph V) where
  pair : V ≃ V
  involutive : Function.Involutive pair
  pairedAdj : ∀ x, G.Adj x (pair x)
  mapAdj_iff : ∀ x y, G.Adj (pair x) (pair y) ↔ G.Adj x y

namespace EdgePairingSymmetry

variable {G : SimpleGraph V}

/-- One `K_{1,1}` copy supported on a pairing orbit. -/
def edgeCopy (C : EdgePairingSymmetry G) (x : V) :
    (star 1).Copy G :=
  starCopy x
    { toFun := fun _ => C.pair x
      inj' := fun i j _ => Subsingleton.elim i j }
    (fun _ => C.pairedAdj x)

@[simp]
theorem edgeCopy_center (C : EdgePairingSymmetry G) (x : V) :
    C.edgeCopy x (starCenter 1) = x :=
  rfl

@[simp]
theorem edgeCopy_leaf (C : EdgePairingSymmetry G) (x : V) :
    C.edgeCopy x (starLeaf (0 : Fin 1)) = C.pair x :=
  rfl

/-- Centers of the pairing edges around an anchor edge. -/
def boundaryCenters [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj] (u : V) :
    Finset V :=
  (G.neighborFinset u).erase (C.pair u)

/-- The edge family covering the external boundary of `{u, pair u}`. -/
noncomputable def boundaryFamily [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj] (u : V) :
    StructureFamily G (star 1) := by
  classical
  exact StructureFamily.ofCopyFinset
    ((C.boundaryCenters u).image C.edgeCopy)

theorem boundaryCenter_mem_removed [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj]
    (u x : V) (hx : x ∈ C.boundaryCenters u) :
    x ∈ (C.boundaryFamily u).removedVertices := by
  classical
  refine
    ⟨(C.edgeCopy x).toSubgraph,
      ⟨C.edgeCopy x, ?_, rfl⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  · exact copy_apply_mem_toSubgraph_verts
      (C.edgeCopy x) (starCenter 1)

theorem boundaryPair_mem_removed [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj]
    (u x : V) (hx : x ∈ C.boundaryCenters u) :
    C.pair x ∈ (C.boundaryFamily u).removedVertices := by
  classical
  refine
    ⟨(C.edgeCopy x).toSubgraph,
      ⟨C.edgeCopy x, ?_, rfl⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  · exact copy_apply_mem_toSubgraph_verts
      (C.edgeCopy x) (starLeaf (0 : Fin 1))

theorem edgeCopy_avoids_anchor_pair [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj]
    (u x : V) (hx : x ∈ C.boundaryCenters u)
    (w : Fin 1 ⊕ Fin 1) :
    C.edgeCopy x w ≠ u ∧ C.edgeCopy x w ≠ C.pair u := by
  classical
  have hxu : x ≠ u := by
    have hxuAdj : G.Adj u x :=
      (G.mem_neighborFinset u x).mp
        (Finset.mem_of_mem_erase hx)
    exact hxuAdj.ne'
  have hxpair : x ≠ C.pair u :=
    Finset.ne_of_mem_erase hx
  rcases w with center | leaf
  · have hcenter : center = 0 := Fin.eq_zero center
    subst center
    exact ⟨hxu, hxpair⟩
  · have hleaf : leaf = 0 := Fin.eq_zero leaf
    subst leaf
    constructor
    · intro h
      apply hxpair
      calc
        x = C.pair (C.pair x) := (C.involutive x).symm
        _ = C.pair u := congrArg C.pair h
    · exact fun h => hxu (C.pair.injective h)

/-- Neither endpoint of the anchor edge is deleted. -/
theorem anchor_pair_mem_remaining [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj] (u : V) :
    u ∈ (C.boundaryFamily u).remainingVertices ∧
      C.pair u ∈ (C.boundaryFamily u).remainingVertices := by
  classical
  constructor
  · change u ∉ (C.boundaryFamily u).removedVertices
    rintro ⟨S, ⟨f, hf, rfl⟩, hu⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
    rw [mem_copy_toSubgraph_verts_iff] at hu
    obtain ⟨w, hw⟩ := hu
    exact (C.edgeCopy_avoids_anchor_pair u x hx w).1 hw
  · change C.pair u ∉ (C.boundaryFamily u).removedVertices
    rintro ⟨S, ⟨f, hf, rfl⟩, hu⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
    rw [mem_copy_toSubgraph_verts_iff] at hu
    obtain ⟨w, hw⟩ := hu
    exact (C.edgeCopy_avoids_anchor_pair u x hx w).2 hw

/-- The pairing boundary family has at most `degree(u) - 1` members. -/
theorem boundaryFamily_size_le [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj] (u : V) :
    (C.boundaryFamily u).size ≤ G.degree u - 1 := by
  classical
  calc
    (C.boundaryFamily u).size ≤
        ((C.boundaryCenters u).image C.edgeCopy).card :=
      StructureFamily.size_ofCopyFinset_le _
    _ ≤ (C.boundaryCenters u).card := Finset.card_image_le
    _ = G.degree u - 1 := by
      rw [boundaryCenters, Finset.card_erase_of_mem]
      · rfl
      · exact
          (G.mem_neighborFinset u (C.pair u)).mpr
            (C.pairedAdj u)

/-- There is enough room outside a finite removed set and two named points. -/
theorem exists_outside_removed_pair [Fintype V] [DecidableEq V]
    (R : Set V) (hRfinite : R.Finite) (u v : V)
    (hroom : R.ncard + 2 < Fintype.card V) :
    ∃ w : V, w ∉ R ∧ w ∉ ({u, v} : Set V) := by
  classical
  let Rf := hRfinite.toFinset
  let A : Finset V := Rf ∪ {u, v}
  have hAcard : A.card < (Finset.univ : Finset V).card := by
    calc
      A.card ≤ Rf.card + ({u, v} : Finset V).card :=
        Finset.card_union_le _ _
      _ ≤ Rf.card + 2 := by
        gcongr
        exact Finset.card_le_two
      _ = R.ncard + 2 := by
        rw [Set.ncard_eq_toFinset_card R hRfinite]
      _ < Fintype.card V := hroom
      _ = (Finset.univ : Finset V).card := by simp
  obtain ⟨w, _, hwA⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hAcard
  refine ⟨w, ?_, ?_⟩
  · intro hwR
    apply hwA
    exact Finset.mem_union_left _ (by simpa [Rf] using hwR)
  · intro hwPair
    apply hwA
    exact Finset.mem_union_right _ (by simpa using hwPair)

/--
The pairing family is a legal edge-structure cut whenever the host has more
than twice the anchor degree vertices.
-/
noncomputable def boundaryCoverCertificate
    [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj]
    (u : V) (hroom : 2 * G.degree u < Fintype.card V) :
    StructureBoundaryCoverCertificate (C.boundaryFamily u) := by
  classical
  let F := C.boundaryFamily u
  have hanchors := C.anchor_pair_mem_remaining u
  have hpair_ne : C.pair u ≠ u := (C.pairedAdj u).ne'
  have hdegree_pos : 1 ≤ G.degree u := by
    change 1 ≤ (G.neighborFinset u).card
    exact Finset.one_le_card.mpr
      ⟨C.pair u,
        (G.mem_neighborFinset u (C.pair u)).mpr (C.pairedAdj u)⟩
  obtain ⟨hremovedFinite, hremovedCard⟩ :=
    F.removedVertices_ncard_le
  have hremovedCard' :
      F.removedVertices.ncard ≤ 2 * F.size := by
    simpa using hremovedCard
  have hfamilySize :
      F.size ≤ G.degree u - 1 := by
    simpa [F] using C.boundaryFamily_size_le u
  have hremovedRoom :
      F.removedVertices.ncard + 2 < Fintype.card V := by
    calc
      F.removedVertices.ncard + 2 ≤ 2 * F.size + 2 := by
        omega
      _ ≤ 2 * (G.degree u - 1) + 2 := by
        omega
      _ = 2 * G.degree u := by omega
      _ < Fintype.card V := hroom
  let outsideExists :=
    exists_outside_removed_pair
      F.removedVertices hremovedFinite u (C.pair u) hremovedRoom
  let outside := Classical.choose outsideExists
  have houtside := Classical.choose_spec outsideExists
  refine
    { anchor := {u, C.pair u}
      anchorSurvivor := ⟨u, by simp, hanchors.1⟩
      separatedOrSubsingleton := Or.inl
        ⟨outside, ?_, houtside.2⟩
      boundaryRemoved := ?_ }
  · change outside ∉ F.removedVertices
    exact houtside.1
  · intro a ha b hab hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha | ha
    · rw [ha] at hab
      have hbpair : b ≠ C.pair u := by
        intro h
        apply hb
        simp [h]
      apply C.boundaryCenter_mem_removed u b
      exact Finset.mem_erase.mpr
        ⟨hbpair, (G.mem_neighborFinset u b).mpr hab⟩
    · rw [ha] at hab
      let x := C.pair b
      have hxu : G.Adj u x := by
        have hmapped :=
          (C.mapAdj_iff (C.pair u) b).mpr hab
        simpa [x, C.involutive u] using hmapped
      have hxpair : x ≠ C.pair u := by
        intro h
        have hbu : b = u := by
          calc
            b = C.pair (C.pair b) := (C.involutive b).symm
            _ = C.pair (C.pair u) := congrArg C.pair h
            _ = u := C.involutive u
        apply hb
        simp [hbu]
      have hxcenter : x ∈ C.boundaryCenters u :=
        Finset.mem_erase.mpr
          ⟨hxpair, (G.mem_neighborFinset u x).mpr hxu⟩
      have hpairRemoved := C.boundaryPair_mem_removed u x hxcenter
      simpa [x, C.involutive b] using hpairRemoved

/-- A pairing symmetry gives the standard `degree - 1` upper bound. -/
theorem structureConnectivity_upper [Fintype V] [DecidableEq V]
    (C : EdgePairingSymmetry G) [DecidableRel G.Adj]
    (u : V) (hroom : 2 * G.degree u < Fintype.card V) :
    structureConnectivity G (star 1) ≤ ((G.degree u - 1 : ℕ) : ℕ∞) := by
  let certificate := C.boundaryCoverCertificate u hroom
  exact
    structureConnectivity_le_of_cut_size_le
      (C.boundaryFamily u)
      certificate.isCut
      (C.boundaryFamily_size_le u)

end EdgePairingSymmetry

/-- Elementary room inequality used by all binary cube families. -/
theorem two_mul_lt_two_pow_of_three_le :
    ∀ n : ℕ, 3 ≤ n → 2 * n < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
      rw [pow_succ]
      have htwo : 2 < 2 ^ n := by omega
      omega

end TopoProof
