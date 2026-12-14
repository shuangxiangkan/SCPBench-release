import Prover.Constructions.TwistScheduleEdgePairing
import Prover.Topologies.FixedZCube

namespace TopoProof

/-- The fixed-Z cross at tail dimension `k` is the identity. -/
theorem fixedZCube_base_cross_eq_refl (k : ℕ) :
    (twistAsMatchingSchedule (fixedZCubeSchedule k)).cross k =
      Equiv.refl (HypercubeVertex k) := by
  apply Equiv.ext
  intro x
  funext i
  simp [
    twistAsMatchingSchedule,
    scheduledTwistEquiv,
    fixedZCubeSchedule,
    fixedZCubeWidth,
    twistPrefix,
  ]

/--
For `Z_{n,k}`, the coordinate immediately before the final `k` coordinates
commutes with every later cross matching.
-/
theorem fixedZCube_cross_commutes_offset
    (k r : ℕ) (x : HypercubeVertex (k + 1 + r)) :
    (twistAsMatchingSchedule (fixedZCubeSchedule k)).cross
          (k + 1 + r)
          (flipCoordinate x ⟨r, by omega⟩) =
      flipCoordinate
        ((twistAsMatchingSchedule (fixedZCubeSchedule k)).cross
          (k + 1 + r) x)
        ⟨r, by omega⟩ := by
  let width := fixedZCubeWidth k (k + 1 + r)
  have hwidth : width ≤ k := by
    dsimp [width]
    rw [fixedZCubeWidth, if_neg (by omega)]
    exact Nat.min_le_left _ _
  have hbefore : r < (k + 1 + r) - width := by
    omega
  exact
    twistPrefix_flipCoordinate_of_before_partner
      ((fixedZCubeSchedule k).disjoint (k + 1 + r))
      x ⟨r, by omega⟩ hbefore

/--
The stable edge pairing for `Z_{r+3,2}`, retaining the explicit coordinate
used by the recursive construction.
-/
noncomputable def fixedZCubeK2EdgePairingBundle :
    ∀ r,
      {C : EdgePairingSymmetry
          (matchingScheduleCube
            (twistAsMatchingSchedule (fixedZCubeSchedule 2))
            (2 + 1 + r)) //
        C.pair = coordinateFlipEquiv ⟨r, by omega⟩}
  | 0 => by
      let C :=
        matchingScheduleCubeLeadingEdgePairing
          (twistAsMatchingSchedule (fixedZCubeSchedule 2))
          2
          (fixedZCube_base_cross_eq_refl 2)
      exact ⟨C, rfl⟩
  | r + 1 => by
      let previous := fixedZCubeK2EdgePairingBundle r
      let C :=
        matchingScheduleCubeLiftCoordinateEdgePairing
          (twistAsMatchingSchedule (fixedZCubeSchedule 2))
          (2 + 1 + r)
          ⟨r, by omega⟩
          previous.1
          previous.2
          (by
            intro x
            exact fixedZCube_cross_commutes_offset 2 r x)
      exact ⟨C, rfl⟩

/-- Fixed-parameter `Z_{n,2}` satisfies the edge-pairing class. -/
noncomputable def fixedZCubeK2EdgePairingClass :
    MatchingScheduleEdgePairingClass
      (twistAsMatchingSchedule (fixedZCubeSchedule 2)) where
  minDimension := 3
  pairing := by
    intro n hn
    have hshape : 2 + 1 + (n - 3) = n := by omega
    rw [← hshape]
    exact (fixedZCubeK2EdgePairingBundle (n - 3)).1

/-- A concrete `n - 1` edge-family disconnecting `Z_{n,2}`. -/
theorem fixedZCubeK2K11_upper_cut :
    ∀ n, 3 ≤ n →
      ∃ F : StructureFamily (fixedZCube 2 n) (star 1),
        F.IsCut ∧ F.size ≤ n - 1 := by
  intro n hn
  rw [fixedZCube, ←
    matchingScheduleCube_twistAsMatchingSchedule
      (fixedZCubeSchedule 2) n]
  exact
    matchingScheduleEdgePairingK11_upper_cut
      fixedZCubeK2EdgePairingClass n hn hn

/-- Every `K_{1,1}` structure cut of `Z_{n,2}` has at least `n - 1` members. -/
theorem fixedZCubeK2K11_every_cut_lower :
    ∀ n, 3 ≤ n →
      ∀ F : StructureFamily (fixedZCube 2 n) (star 1),
        F.IsCut → n - 1 ≤ F.size := by
  intro n hn
  rw [fixedZCube, ←
    matchingScheduleCube_twistAsMatchingSchedule
      (fixedZCubeSchedule 2) n]
  exact
    matchingScheduleCubeK11_every_cut_lower
      (twistAsMatchingSchedule (fixedZCubeSchedule 2)) n hn

/--
Machine-checked discovery:
`κ(Z_{n,2}; K_{1,1}) = n - 1` for every `n ≥ 3`.
-/
theorem fixedZCubeK2K11_structureConnectivity :
    ∀ n, 3 ≤ n →
      structureConnectivity (fixedZCube 2 n) (star 1) =
        (((n - 1 : ℕ) : ℕ∞)) := by
  intro n hn
  rw [fixedZCube, ←
    matchingScheduleCube_twistAsMatchingSchedule
      (fixedZCubeSchedule 2) n]
  exact
    matchingScheduleEdgePairingK11_structureConnectivity
      fixedZCubeK2EdgePairingClass n (by
        change 3 ≤ n
        exact hn) hn

end TopoProof
