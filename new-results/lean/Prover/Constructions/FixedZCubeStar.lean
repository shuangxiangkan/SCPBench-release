import Prover.Constructions.TwistedHypercubeStarLower
import Prover.Topologies.FixedZCube

namespace TopoProof

/-- The schedule-generic zero-boundary cover specialized to `Z_{n,k}`. -/
theorem fixedZCubeK12_upper_cut :
    ∀ (k n : ℕ), 3 ≤ n →
      ∃ F : StructureFamily (fixedZCube k n) (star 2),
        F.IsCut ∧ F.size ≤ (n + 1) / 2 := by
  intro k n hn
  simpa [fixedZCube] using
    twistedHypercubeK12_upper_cut (fixedZCubeSchedule k) n hn

/-- Every `K_{1,2}` structure cut of `Z_{n,k}` has the claimed size. -/
theorem fixedZCubeK12_every_cut_lower :
    ∀ (k n : ℕ), 3 ≤ n →
      ∀ F : StructureFamily (fixedZCube k n) (star 2),
        F.IsCut → (n + 1) / 2 ≤ F.size := by
  intro k n hn
  simpa [fixedZCube] using
    twistedHypercubeK12_every_cut_lower
      (fixedZCubeSchedule k) n hn

/-- Fixed-parameter wrapper used by the executable discovery task. -/
theorem fixedZCubeTwoK12_upper_cut :
    ∀ (n : ℕ), 3 ≤ n →
      ∃ F : StructureFamily (fixedZCube 2 n) (star 2),
        F.IsCut ∧ F.size ≤ (n + 1) / 2 :=
  fixedZCubeK12_upper_cut 2

/-- Fixed-parameter lower-bound wrapper used by the discovery task. -/
theorem fixedZCubeTwoK12_every_cut_lower :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ F : StructureFamily (fixedZCube 2 n) (star 2),
        F.IsCut → (n + 1) / 2 ≤ F.size :=
  fixedZCubeK12_every_cut_lower 2

/--
Machine-checked theorem, uniform in the fixed parameter:
`κ(Z_{n,k}; K_{1,2}) = ceil(n / 2)` for every `k` and every `n ≥ 3`.
-/
theorem fixedZCubeK12_structureConnectivity :
    ∀ (k n : ℕ), 3 ≤ n →
      structureConnectivity
          (fixedZCube k n) (star 2) =
        (((n + 1) / 2 : ℕ) : ℕ∞) := by
  intro k n hn
  apply le_antisymm
  · obtain ⟨F, hcut, hsize⟩ := fixedZCubeK12_upper_cut k n hn
    exact structureConnectivity_le_of_cut_size_le F hcut hsize
  · exact
      le_structureConnectivity
        ((n + 1) / 2)
        (fixedZCubeK12_every_cut_lower k n hn)

end TopoProof
