import Prover.Certificates.EdgeBoundaryCover
import Prover.Certificates.EdgePairing
import Prover.Certificates.RigidEdgeCapacity
import Prover.Constructions.TwistedHypercubeEdgeLower
import Prover.Topologies.SpinedCube
import Prover.Topologies.TwistedHypercubeCritical

namespace TopoProof

/-- Coordinate flip used by the two finite transition dimensions. -/
def spinedCoordinateFlipEquiv {n : ℕ} (i : Fin n) :
    HypercubeVertex n ≃ HypercubeVertex n where
  toFun := fun x => flipCoordinate x i
  invFun := fun x => flipCoordinate x i
  left_inv := fun x => flipCoordinate_flipCoordinate_same x i
  right_inv := fun x => flipCoordinate_flipCoordinate_same x i

/-- A reduction-friendly equality procedure for finite bit vectors. -/
def spinedHypercubeVertexDecidableEq (n : ℕ) :
    DecidableEq (HypercubeVertex n) :=
  fun x y =>
    decidable_of_iff (∀ i, x i = y i)
      ⟨fun h => funext h, fun h i => congrFun h i⟩

set_option maxHeartbeats 2000000 in
/-- Edge-pairing symmetry certifying the two-copy upper bound in `SQ_3`. -/
noncomputable def spinedCubeThreeEdgePairing :
    EdgePairingSymmetry (spinedCube 3) where
  pair := spinedCoordinateFlipEquiv (1 : Fin 3)
  involutive := fun x =>
    flipCoordinate_flipCoordinate_same x (1 : Fin 3)
  pairedAdj := by
    letI : DecidableEq (HypercubeVertex 3) :=
      spinedHypercubeVertexDecidableEq 3
    decide
  mapAdj_iff := by
    letI : DecidableEq (HypercubeVertex 3) :=
      spinedHypercubeVertexDecidableEq 3
    decide

set_option maxHeartbeats 3000000 in
/-- Edge-pairing symmetry certifying the three-copy upper bound in `SQ_4`. -/
noncomputable def spinedCubeFourEdgePairing :
    EdgePairingSymmetry (spinedCube 4) where
  pair := spinedCoordinateFlipEquiv (2 : Fin 4)
  involutive := fun x =>
    flipCoordinate_flipCoordinate_same x (2 : Fin 4)
  pairedAdj := by
    letI : DecidableEq (HypercubeVertex 4) :=
      spinedHypercubeVertexDecidableEq 4
    decide
  mapAdj_iff := by
    letI : DecidableEq (HypercubeVertex 4) :=
      spinedHypercubeVertexDecidableEq 4
    decide

/-- Isolating one vertex gives an `n`-edge structure cut in `SQ_n`. -/
theorem spinedCubeK11_upper_cut :
    ∀ n, 3 ≤ n →
      ∃ F : StructureFamily (spinedCube n) (star 1),
        F.IsCut ∧ F.size ≤ n := by
  intro n hn
  obtain ⟨certificate⟩ :=
    edgeIndexedBoundaryCover_of_regular_degree
      (spinedCube n)
      n
      (by omega)
      (twistedHypercube_degree spinedCubeSchedule n)
      (zeroVertex n)
  exact certificate.exists_cut

/-- The vertex-isolation upper cut restricted to the stable `n >= 5` regime. -/
theorem spinedCubeK11_upper_cut_five :
    ∀ n, 5 ≤ n →
      ∃ F : StructureFamily (spinedCube n) (star 1),
        F.IsCut ∧ F.size ≤ n := by
  intro n hn
  exact spinedCubeK11_upper_cut n (by omega)

/-- Every `K_{1,1}` structure cut of `SQ_n` has at least `n - 1` members. -/
theorem spinedCubeK11_every_cut_lower :
    ∀ n, 3 ≤ n →
      ∀ F : StructureFamily (spinedCube n) (star 1),
        F.IsCut → n - 1 ≤ F.size := by
  intro n hn
  simpa [spinedCube] using
    twistedHypercubeK11_every_cut_lower
      spinedCubeSchedule n hn

/--
Every `K_{1,1}` structure cut of `SQ_n`, for `n >= 5`, has at least `n`
members.

The critical separator theorem reduces a disconnected remainder to a
singleton or an edge. The singleton needs one fault edge per neighbor. For
the edge case, spined-cube rigidity leaves one boundary vertex unpaired and
forces the same `n`-copy lower bound.
-/
theorem spinedCubeK11_every_cut_lower_exact
    {n : ℕ} (hn : 5 ≤ n) :
    ∀ F : StructureFamily (spinedCube n) (star 1),
      F.IsCut → n ≤ F.size := by
  obtain ⟨m, hnm⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by omega⟩
  subst n
  intro F hcut
  by_contra htarget
  have hsize : F.size ≤ m := by omega
  have lowerOfIsolated :
      ∀ x : F.RemainingVertex,
        (∀ y : F.RemainingVertex,
          ¬F.remainingGraph.Adj x y) →
        m + 1 ≤ F.size := by
    intro x hisolated
    have hremoved :
        ∀ y,
          (spinedCube (m + 1)).Adj x.1 y →
            y ∈ F.removedVertices := by
      intro y hxy
      by_contra hyRemoved
      let y' : F.RemainingVertex :=
        ⟨y, Set.mem_compl hyRemoved⟩
      exact hisolated y'
        (SimpleGraph.induce_adj.mpr hxy)
    have hlower :=
      starOne_removed_neighbors_boundary_of_neighbors_not_adj
        (spinedCube (m + 1))
        (twistedHypercube_neighbors_not_adj
          spinedCubeSchedule (m + 1))
        F x.1 hremoved
    rw [
      show (spinedCube (m + 1)).degree x.1 = m + 1 by
        exact twistedHypercube_degree
          spinedCubeSchedule (m + 1) x.1,
    ] at hlower
    exact hlower
  rcases hcut with
    ⟨hnonempty, hdisconnected | hsubsingleton⟩
  · obtain ⟨hremovedFinite, hremovedCard⟩ :=
      F.removedVertices_ncard_le
    have hremovedUpper :
        F.removedVertices.ncard ≤ 2 * m := by
      have hstarCard :
          Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by simp
      rw [hstarCard] at hremovedCard
      omega
    have hprofile :=
      twistedHypercube_connected_or_small_component_at_critical
        spinedCubeSchedule (by omega)
        F.removedVertices hremovedUpper
    change
      F.remainingGraph.Connected ∨
        Nonempty
          (AtMostTwoComponentWitness F.remainingGraph)
      at hprofile
    rcases hprofile with hconnected | hwitness
    · exact hdisconnected hconnected
    · obtain ⟨witness⟩ := hwitness
      letI : Fintype F.RemainingVertex :=
        Fintype.ofFinite F.RemainingVertex
      rcases
          isolated_or_edge_of_reachableComponent_ncard_le_two
            F.remainingGraph witness.anchor
              witness.componentCard with
        hisolated | ⟨y, hxy, hcomponent⟩
      · exact htarget
          (lowerOfIsolated witness.anchor hisolated)
      · apply htarget
        exact
          starOne_cut_size_of_rigid_two_vertex_component
            (spinedCube (m + 1))
            (m + 1)
            (twistedHypercube_degree
              spinedCubeSchedule (m + 1))
            (twistedHypercube_neighbors_not_adj
              spinedCubeSchedule (m + 1))
            (spinedCube_everyEdgeRigid (by omega))
            F witness.anchor y hxy hcomponent
  · obtain ⟨x⟩ := hnonempty
    apply htarget
    apply lowerOfIsolated x
    intro y hxy
    exact hxy.ne (hsubsingleton.elim _ _)

/-- Explicitly quantified wrapper used by deterministic proof compilation. -/
theorem spinedCubeK11_every_cut_lower_exact_all :
    ∀ n : ℕ, 5 ≤ n →
      ∀ F : StructureFamily (spinedCube n) (star 1),
        F.IsCut → n ≤ F.size := by
  intro n hn
  exact spinedCubeK11_every_cut_lower_exact hn

/-- Exact `K_{1,1}` structure connectivity of the spined cube for `n >= 5`. -/
theorem spinedCubeK11_structureConnectivity_exact
    {n : ℕ} (hn : 5 ≤ n) :
    structureConnectivity (spinedCube n) (star 1) =
      (n : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨F, hcut, hsize⟩ :=
      spinedCubeK11_upper_cut n (by omega)
    exact structureConnectivity_le_of_cut_size_le
      F hcut hsize
  · exact
      le_structureConnectivity
        n
        (spinedCubeK11_every_cut_lower_exact hn)

/-- Exact transition value `κ(SQ_3; K_{1,1}) = 2`. -/
theorem spinedCubeThreeK11_structureConnectivity :
    structureConnectivity (spinedCube 3) (star 1) =
      (2 : ℕ∞) := by
  apply le_antisymm
  · have hroom :
        2 * (spinedCube 3).degree (zeroVertex 3) <
          Fintype.card (HypercubeVertex 3) := by
      change
        2 *
            (twistedHypercube spinedCubeSchedule 3).degree
              (zeroVertex 3) <
          Fintype.card (HypercubeVertex 3)
      rw [
        twistedHypercube_degree
          spinedCubeSchedule 3 (zeroVertex 3),
        card_hypercubeVertex,
      ]
      norm_num
    have hdegree :
        (spinedCube 3).degree (zeroVertex 3) = 3 :=
      twistedHypercube_degree
        spinedCubeSchedule 3 (zeroVertex 3)
    simpa [hdegree] using
      spinedCubeThreeEdgePairing.structureConnectivity_upper
        (zeroVertex 3) hroom
  · exact
      le_structureConnectivity 2
        (spinedCubeK11_every_cut_lower 3 (by omega))

/-- Exact transition value `κ(SQ_4; K_{1,1}) = 3`. -/
theorem spinedCubeFourK11_structureConnectivity :
    structureConnectivity (spinedCube 4) (star 1) =
      (3 : ℕ∞) := by
  apply le_antisymm
  · have hroom :
        2 * (spinedCube 4).degree (zeroVertex 4) <
          Fintype.card (HypercubeVertex 4) := by
      change
        2 *
            (twistedHypercube spinedCubeSchedule 4).degree
              (zeroVertex 4) <
          Fintype.card (HypercubeVertex 4)
      rw [
        twistedHypercube_degree
          spinedCubeSchedule 4 (zeroVertex 4),
        card_hypercubeVertex,
      ]
      norm_num
    have hdegree :
        (spinedCube 4).degree (zeroVertex 4) = 4 :=
      twistedHypercube_degree
        spinedCubeSchedule 4 (zeroVertex 4)
    simpa [hdegree] using
      spinedCubeFourEdgePairing.structureConnectivity_upper
        (zeroVertex 4) hroom
  · exact
      le_structureConnectivity 3
        (spinedCubeK11_every_cut_lower 4 (by omega))

/-- Complete piecewise `K_{1,1}` structure-connectivity formula for `SQ_n`. -/
theorem spinedCubeK11_structureConnectivity :
    ∀ n : ℕ, 3 ≤ n →
      structureConnectivity (spinedCube n) (star 1) =
        if n ≤ 4 then (((n - 1 : ℕ) : ℕ∞))
        else (n : ℕ∞) := by
  intro n hn
  by_cases hsmall : n ≤ 4
  · have hcases : n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl
    · simpa using spinedCubeThreeK11_structureConnectivity
    · simpa using spinedCubeFourK11_structureConnectivity
  · have hlarge : 5 ≤ n := by omega
    simp [hsmall, spinedCubeK11_structureConnectivity_exact hlarge]

/-- Checked interval retained for all dimensions beginning at three. -/
theorem spinedCubeK11_structureConnectivity_bounds :
    ∀ n, 3 ≤ n →
      (((n - 1 : ℕ) : ℕ∞)) ≤
          structureConnectivity (spinedCube n) (star 1) ∧
        structureConnectivity (spinedCube n) (star 1) ≤
          (n : ℕ∞) := by
  intro n hn
  constructor
  · exact
      le_structureConnectivity
        (n - 1)
        (spinedCubeK11_every_cut_lower n hn)
  · obtain ⟨F, hcut, hsize⟩ := spinedCubeK11_upper_cut n hn
    exact structureConnectivity_le_of_cut_size_le F hcut hsize

end TopoProof
