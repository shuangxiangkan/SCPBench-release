import Prover.Constructions.MatchingScheduleCubeEdgePairing
import Prover.Topologies.VarietalHypercube

namespace TopoProof

/-- The varietal shear commutes with flipping the final coordinate. -/
theorem varietalShear_flip_last (r : ℕ)
    (x : HypercubeVertex (r + 1)) :
    varietalShear (flipCoordinate x (Fin.last r)) =
      flipCoordinate (varietalShear x) (Fin.last r) := by
  funext i
  by_cases hi : i.val = 1
  · by_cases hilast : i = Fin.last r
    · have hr : r = 1 := by
        have hval := congrArg Fin.val hilast
        simp only [Fin.val_last] at hval
        omega
      subst r
      subst i
      cases hzero : x (0 : Fin 2) <;>
        cases hlast : x (Fin.last 1) <;>
        simp [varietalShear, flipCoordinate, hzero, hlast]
    · have hzero : (0 : Fin (r + 1)) ≠ Fin.last r := by
        intro h
        have hlastzero := congrArg Fin.val h
        simp at hlastzero
        omega
      simp [varietalShear, flipCoordinate, hi, hilast, hzero]
  · by_cases hilast : i = Fin.last r
    · subst i
      by_cases hrzero : r = 0
      · subst r
        simp [varietalShear, flipCoordinate]
      · have hrone : r ≠ 1 := by
          intro h
          apply hi
          simp [h]
        simp [varietalShear, flipCoordinate, hrzero, hrone]
    · simp [varietalShear, flipCoordinate, hi, hilast]

/-- The varietal cross matching commutes with the final coordinate flip. -/
theorem varietalCrossEquiv_flip_last (r : ℕ)
    (x : HypercubeVertex (r + 1)) :
    varietalHypercubeSchedule.cross (r + 1)
        (flipCoordinate x (Fin.last r)) =
      flipCoordinate
        (varietalHypercubeSchedule.cross (r + 1) x)
        (Fin.last r) := by
  simp only [
    varietalHypercubeSchedule,
    varietalCrossEquiv_apply,
    varietalCross,
  ]
  split
  · exact varietalShear_flip_last r x
  · rfl

/-- In dimension zero the varietal cross equivalence is the identity. -/
theorem varietalCrossEquiv_zero_eq_refl :
    varietalHypercubeSchedule.cross 0 =
      Equiv.refl (HypercubeVertex 0) := by
  apply Equiv.ext
  intro x
  exact Subsingleton.elim _ _

/--
The edge pairing at dimension `r + 1`, together with its explicit final
coordinate representation.
-/
noncomputable def varietalHypercubeEdgePairingBundle :
    ∀ r,
      {C : EdgePairingSymmetry (varietalHypercube (r + 1)) //
        C.pair = coordinateFlipEquiv (Fin.last r)}
  | 0 => by
      let C :=
        matchingScheduleCubeLeadingEdgePairing
          varietalHypercubeSchedule 0
          varietalCrossEquiv_zero_eq_refl
      exact ⟨C, rfl⟩
  | r + 1 => by
      let previous := varietalHypercubeEdgePairingBundle r
      let C :=
        matchingScheduleCubeLiftCoordinateEdgePairing
          varietalHypercubeSchedule
          (r + 1)
          (Fin.last r)
          previous.1
          previous.2
          (varietalCrossEquiv_flip_last r)
      exact ⟨C, rfl⟩

/-- Varietal hypercubes satisfy the reusable edge-pairing class. -/
noncomputable def varietalHypercubeEdgePairingClass :
    MatchingScheduleEdgePairingClass varietalHypercubeSchedule where
  minDimension := 1
  pairing := by
    intro n hn
    have hshape : n = (n - 1) + 1 := by omega
    rw [hshape]
    exact (varietalHypercubeEdgePairingBundle (n - 1)).1

/-- A concrete `n - 1` edge-family disconnecting `VQ_n`. -/
theorem varietalHypercubeK11_upper_cut :
    ∀ n, 3 ≤ n →
      ∃ F : StructureFamily (varietalHypercube n) (star 1),
        F.IsCut ∧ F.size ≤ n - 1 := by
  intro n hn
  exact
    matchingScheduleEdgePairingK11_upper_cut
      varietalHypercubeEdgePairingClass n (by
        change 1 ≤ n
        omega) hn

/-- Every `K_{1,1}` structure cut of `VQ_n` has at least `n - 1` members. -/
theorem varietalHypercubeK11_every_cut_lower :
    ∀ n, 3 ≤ n →
      ∀ F : StructureFamily (varietalHypercube n) (star 1),
        F.IsCut → n - 1 ≤ F.size := by
  intro n hn
  exact
    matchingScheduleCubeK11_every_cut_lower
      varietalHypercubeSchedule n hn

/--
Machine-checked discovery:
`κ(VQ_n; K_{1,1}) = n - 1` for every `n ≥ 3`.
-/
theorem varietalHypercubeK11_structureConnectivity :
    ∀ n, 3 ≤ n →
      structureConnectivity (varietalHypercube n) (star 1) =
        (((n - 1 : ℕ) : ℕ∞)) := by
  intro n hn
  exact
    matchingScheduleEdgePairingK11_structureConnectivity
      varietalHypercubeEdgePairingClass n (by
        change 1 ≤ n
        omega) hn

end TopoProof
