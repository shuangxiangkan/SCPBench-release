import Prover.Constructions.StableBasisMatchingScheduleStar
import Prover.Topologies.VarietalHypercube
import Mathlib.Tactic.FinCases

namespace TopoProof

/-- The final two coordinate neighbors of zero share a center in `VQ_3`. -/
theorem varietalHypercube_three_last_pair_adj :
    (varietalHypercube 3).Adj
        (twoBasisCenter (1 : Fin 3) (2 : Fin 3))
        (flipCoordinate (zeroVertex 3) (1 : Fin 3)) ∧
      (varietalHypercube 3).Adj
        (twoBasisCenter (1 : Fin 3) (2 : Fin 3))
        (flipCoordinate (zeroVertex 3) (2 : Fin 3)) := by
  decide

/-- Pair `0` uses coordinates `(0,2)` and pair `1` uses `(1,2)`. -/
def varietalThreePairEmbedding (i : Fin 2) : Fin 2 ↪ Fin 3 where
  toFun r := if r = 0 then i.castSucc else (2 : Fin 3)
  inj' := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · have hvalues := congrArg Fin.val hab
      simp [ha, hb] at hvalues
      omega
    · have hvalues := congrArg Fin.val hab
      simp [ha, hb] at hvalues
      omega
    · apply Fin.ext
      omega

@[simp]
theorem varietalThreePairEmbedding_zero (i : Fin 2) :
    varietalThreePairEmbedding i 0 = i.castSucc := by
  simp [varietalThreePairEmbedding]

@[simp]
theorem varietalThreePairEmbedding_one (i : Fin 2) :
    varietalThreePairEmbedding i 1 = (2 : Fin 3) := by
  simp [varietalThreePairEmbedding]

def varietalThreeZeroNeighborEmbedding (i : Fin 2) :
    Fin 2 ↪ HypercubeVertex 3 where
  toFun r :=
    flipCoordinate
      (zeroVertex 3) (varietalThreePairEmbedding i r)
  inj' := by
    intro a b hab
    apply (varietalThreePairEmbedding i).injective
    exact flipCoordinate_injective (zeroVertex 3) hab

theorem varietalHypercube_three_pair_adj (i : Fin 2) :
    (varietalHypercube 3).Adj
        (twoBasisCenter i.castSucc (2 : Fin 3))
        (flipCoordinate (zeroVertex 3) i.castSucc) ∧
      (varietalHypercube 3).Adj
        (twoBasisCenter i.castSucc (2 : Fin 3))
        (flipCoordinate (zeroVertex 3) (2 : Fin 3)) := by
  fin_cases i
  · change
      (matchingScheduleCube varietalHypercubeSchedule 3).Adj
          (twoBasisCenter (0 : Fin 3) (2 : Fin 3))
          (flipCoordinate (zeroVertex 3) (0 : Fin 3)) ∧
        (matchingScheduleCube varietalHypercubeSchedule 3).Adj
          (twoBasisCenter (0 : Fin 3) (2 : Fin 3))
          (flipCoordinate (zeroVertex 3) (2 : Fin 3))
    exact
      matchingScheduleCube_twoBasisCenter_adj
        varietalHypercubeSchedule
        varietalHypercube_stableTailBasis
        (0 : Fin 3) (2 : Fin 3) (by norm_num)
  · simpa using varietalHypercube_three_last_pair_adj

noncomputable def varietalHypercubeThreeStarCopy (i : Fin 2) :
    (star 2).Copy (varietalHypercube 3) :=
  starCopy
    (twoBasisCenter i.castSucc (2 : Fin 3))
    (varietalThreeZeroNeighborEmbedding i)
    (by
      intro r
      have hadj := varietalHypercube_three_pair_adj i
      fin_cases r
      · simpa [varietalThreeZeroNeighborEmbedding] using hadj.1
      · simpa [varietalThreeZeroNeighborEmbedding] using hadj.2)

/-- Explicit two-star boundary cover for the base case `VQ_3`. -/
noncomputable def varietalHypercubeThreeBoundaryCover :
    IndexedBoundaryCoverCertificate
      (varietalHypercube 3)
      (star 2)
      (zeroVertex 3)
      2 where
  copy := varietalHypercubeThreeStarCopy
  anchorAvoided := by
    intro i w
    rcases w with center | leaf
    · have hcenter : center = 0 := Fin.eq_zero center
      subst center
      exact
        twoBasisCenter_ne_zero
          i.castSucc (2 : Fin 3)
          (by
            apply Fin.ne_of_val_ne
            exact Nat.ne_of_lt i.isLt)
    · exact
        flipCoordinate_ne_self
          (zeroVertex 3)
          (varietalThreePairEmbedding i leaf)
  coversBoundary := by
    intro x hx
    have hxCube :
        (hypercube 3).Adj (zeroVertex 3) x := by
      exact
        (matchingScheduleCube_zero_adj_iff_hypercube_zero_adj
          varietalHypercubeSchedule 3 x).mp hx
    obtain ⟨c, rfl⟩ :=
      exists_eq_flipCoordinate_of_hypercube_adj hxCube
    fin_cases c
    · refine ⟨0, starLeaf (0 : Fin 2), ?_⟩
      rfl
    · refine ⟨1, starLeaf (0 : Fin 2), ?_⟩
      rfl
    · refine ⟨0, starLeaf (1 : Fin 2), ?_⟩
      rfl

/-- Machine-checked base case `κ(VQ_3;K_{1,2}) = 2`. -/
theorem varietalHypercubeThreeK12_structureConnectivity :
    structureConnectivity
        (varietalHypercube 3) (star 2) =
      ((2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨F, hcut, hsize⟩ :=
      varietalHypercubeThreeBoundaryCover.exists_cut
    exact structureConnectivity_le_of_cut_size_le F hcut hsize
  · norm_num
    exact
      matchingScheduleCubeK12_structureConnectivity_lower
        varietalHypercubeSchedule 3 (by omega)

/-- A zero-boundary `K_{1,2}` cover for every `VQ_n`, including `VQ_3`. -/
theorem varietalHypercubeK12_upper_cut :
    ∀ (n : ℕ), 3 ≤ n →
      ∃ F : StructureFamily (varietalHypercube n) (star 2),
        F.IsCut ∧ F.size ≤ (n + 1) / 2 := by
  intro n hn
  by_cases hthree : n = 3
  · subst n
    simpa using varietalHypercubeThreeBoundaryCover.exists_cut
  · change
      ∃ F : StructureFamily
          (matchingScheduleCube varietalHypercubeSchedule n) (star 2),
        F.IsCut ∧ F.size ≤ (n + 1) / 2
    exact
      (stableBasisK12IndexedBoundaryCover
        varietalHypercubeSchedule
        varietalHypercube_stableTailBasis
        (by omega)).exists_cut

/-- Every `K_{1,2}` structure cut of `VQ_n` has the claimed size. -/
theorem varietalHypercubeK12_every_cut_lower :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ F : StructureFamily (varietalHypercube n) (star 2),
        F.IsCut → (n + 1) / 2 ≤ F.size := by
  intro n hn
  simpa [varietalHypercube] using
    matchingScheduleCubeK12_every_cut_lower
      varietalHypercubeSchedule n hn

/--
Machine-checked theorem:
`κ(VQ_n; K_{1,2}) = ceil(n / 2)` for every `n ≥ 3`.
-/
theorem varietalHypercubeK12_structureConnectivity :
    ∀ (n : ℕ), 3 ≤ n →
      structureConnectivity
          (varietalHypercube n) (star 2) =
        (((n + 1) / 2 : ℕ) : ℕ∞) := by
  intro n hn
  apply le_antisymm
  · obtain ⟨F, hcut, hsize⟩ :=
      varietalHypercubeK12_upper_cut n hn
    exact structureConnectivity_le_of_cut_size_le F hcut hsize
  · exact
      le_structureConnectivity
        ((n + 1) / 2)
        (varietalHypercubeK12_every_cut_lower n hn)

end TopoProof
