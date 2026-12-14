import Prover.Constructions.TwistedHypercubeStarLower
import Prover.Topologies.SpinedCube

namespace TopoProof

/-- The schedule-generic zero-boundary cover specialized to `SQ_n`. -/
theorem spinedCubeK12_upper_cut :
    ∀ (n : ℕ), 3 ≤ n →
      ∃ F : StructureFamily (spinedCube n) (star 2),
        F.IsCut ∧ F.size ≤ (n + 1) / 2 := by
  intro n hn
  simpa [spinedCube] using
    twistedHypercubeK12_upper_cut spinedCubeSchedule n hn

/-- Every `K_{1,2}` structure cut of `SQ_n` has the claimed size. -/
theorem spinedCubeK12_every_cut_lower :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ F : StructureFamily (spinedCube n) (star 2),
        F.IsCut → (n + 1) / 2 ≤ F.size := by
  intro n hn
  simpa [spinedCube] using
    twistedHypercubeK12_every_cut_lower spinedCubeSchedule n hn

/--
Machine-checked theorem:
`κ(SQ_n; K_{1,2}) = ceil(n / 2)` for every `n ≥ 3`.
-/
theorem spinedCubeK12_structureConnectivity :
    ∀ (n : ℕ), 3 ≤ n →
      structureConnectivity
          (spinedCube n) (star 2) =
        (((n + 1) / 2 : ℕ) : ℕ∞) := by
  intro n hn
  apply le_antisymm
  · obtain ⟨F, hcut, hsize⟩ := spinedCubeK12_upper_cut n hn
    exact structureConnectivity_le_of_cut_size_le F hcut hsize
  · exact
      le_structureConnectivity
        ((n + 1) / 2)
        (spinedCubeK12_every_cut_lower n hn)

end TopoProof
