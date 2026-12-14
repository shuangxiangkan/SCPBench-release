import Prover.Certificates.BoundaryCover
import Prover.Constructions.MatchingScheduleCubeStarLower

namespace TopoProof

/-- A vertex with ones in two selected coordinates. -/
def twoBasisCenter {n : ℕ} (i j : Fin n) :
    HypercubeVertex n :=
  flipCoordinate
    (flipCoordinate (zeroVertex n) i) j

theorem twoBasisCenter_ne_zero
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    twoBasisCenter i j ≠ zeroVertex n := by
  exact
    flipCoordinate_flipCoordinate_ne_self
      (zeroVertex n) hij

/--
Under stable-tail-basis matchings, two zero neighbors whose coordinates are
separated by at least two positions share their two-basis vertex as a center.
-/
theorem matchingScheduleCube_twoBasisCenter_adj
    (schedule : MatchingSchedule)
    (hstable : StableTailBasis schedule) :
    ∀ {n : ℕ} (i j : Fin n), i.val + 2 ≤ j.val →
      (matchingScheduleCube schedule n).Adj
          (twoBasisCenter i j)
          (flipCoordinate (zeroVertex n) i) ∧
        (matchingScheduleCube schedule n).Adj
          (twoBasisCenter i j)
          (flipCoordinate (zeroVertex n) j) := by
  intro n
  induction n with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      intro i
      revert i
      refine Fin.cases ?_ (fun i' => ?_)
      · intro j
        revert j
        refine Fin.cases ?_ (fun j' => ?_)
        · intro hij
          simp at hij
        · intro hij
          simp at hij
          have hj' : 1 ≤ j'.val := by omega
          simp only [
            twoBasisCenter,
            flipCoordinate_zeroVertex_zero,
            flipCoordinate_zeroVertex_succ,
            flipCoordinate_prependBit_succ,
          ]
          constructor
          · apply
              (matchingScheduleCube_prependBit_adj_same
                schedule n true _ _).mpr
            exact
              (matchingScheduleCube_zero_adj_flipCoordinate
                schedule j').symm
          · rw [SimpleGraph.adj_comm]
            apply
              (matchingScheduleCube_prependBit_adj_cross
                schedule n _ _).mpr
            exact hstable j' hj'
      · intro j
        revert j
        refine Fin.cases ?_ (fun j' => ?_)
        · intro hij
          simp at hij
        · intro hij
          simp at hij
          simp only [
            twoBasisCenter,
            flipCoordinate_zeroVertex_succ,
            flipCoordinate_prependBit_succ,
            matchingScheduleCube_prependBit_adj_same,
          ]
          exact ih i' j' (by omega)

/-- Left coordinate of the `i`th long-distance boundary pair. -/
def distantPairLeft {n : ℕ} (_hn : 4 ≤ n)
    (i : Fin ((n + 1) / 2)) : Fin n :=
  ⟨i.val, by omega⟩

/-- Right coordinate of the `i`th long-distance boundary pair. -/
def distantPairRight {n : ℕ} (hn : 4 ≤ n)
    (i : Fin ((n + 1) / 2)) : Fin n :=
  if h : i.val < n / 2 then
    ⟨i.val + (n + 1) / 2, by omega⟩
  else
    ⟨n - 1, by omega⟩

theorem distantPair_separated {n : ℕ} (hn : 4 ≤ n)
    (i : Fin ((n + 1) / 2)) :
    (distantPairLeft hn i).val + 2 ≤
      (distantPairRight hn i).val := by
  unfold distantPairLeft distantPairRight
  split
  · change i.val + 2 ≤ i.val + (n + 1) / 2
    omega
  · change i.val + 2 ≤ n - 1
    omega

/-- Two well-separated coordinates selected by one boundary-cover index. -/
def distantPairEmbedding {n : ℕ} (hn : 4 ≤ n)
    (i : Fin ((n + 1) / 2)) : Fin 2 ↪ Fin n where
  toFun r :=
    if r = 0 then distantPairLeft hn i else distantPairRight hn i
  inj' := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · have hcoordinates :
          distantPairLeft hn i = distantPairRight hn i := by
        simpa [ha, hb] using hab
      have hvalues := congrArg Fin.val hcoordinates
      have hseparated := distantPair_separated hn i
      omega
    · have hcoordinates :
          distantPairRight hn i = distantPairLeft hn i := by
        simpa [ha, hb] using hab
      have hvalues := congrArg Fin.val hcoordinates
      have hseparated := distantPair_separated hn i
      omega
    · apply Fin.ext
      omega

@[simp]
theorem distantPairEmbedding_zero {n : ℕ} (hn : 4 ≤ n)
    (i : Fin ((n + 1) / 2)) :
    distantPairEmbedding hn i 0 = distantPairLeft hn i := by
  simp [distantPairEmbedding]

@[simp]
theorem distantPairEmbedding_one {n : ℕ} (hn : 4 ≤ n)
    (i : Fin ((n + 1) / 2)) :
    distantPairEmbedding hn i 1 = distantPairRight hn i := by
  simp [distantPairEmbedding]

/-- Every coordinate occurs in at least one selected long-distance pair. -/
theorem exists_distantPair_coordinate {n : ℕ} (hn : 4 ≤ n)
    (c : Fin n) :
    ∃ i : Fin ((n + 1) / 2),
      c = distantPairEmbedding hn i 0 ∨
        c = distantPairEmbedding hn i 1 := by
  by_cases hleft : c.val < (n + 1) / 2
  · let i : Fin ((n + 1) / 2) := ⟨c.val, hleft⟩
    refine ⟨i, Or.inl ?_⟩
    apply Fin.ext
    simp [i, distantPairLeft]
  · by_cases hlast : c.val = n - 1
    · have hcount : 0 < (n + 1) / 2 := by omega
      let i : Fin ((n + 1) / 2) :=
        ⟨(n + 1) / 2 - 1, by omega⟩
      refine ⟨i, Or.inr ?_⟩
      apply Fin.ext
      change c.val = (distantPairRight hn i).val
      rw [hlast]
      unfold distantPairRight
      split
      next hright =>
        have hi : i.val = (n + 1) / 2 - 1 := rfl
        change n - 1 = i.val + (n + 1) / 2
        rw [hi] at hright ⊢
        omega
      · rfl
    · let i : Fin ((n + 1) / 2) :=
        ⟨c.val - (n + 1) / 2, by omega⟩
      refine ⟨i, Or.inr ?_⟩
      apply Fin.ext
      simp only [distantPairEmbedding_one, distantPairRight]
      rw [dif_pos (by
        dsimp [i]
        omega)]
      dsimp [i]
      omega

/-- The selected zero neighbors used as leaves of one star. -/
def distantZeroNeighborEmbedding {n : ℕ} (hn : 4 ≤ n)
    (i : Fin ((n + 1) / 2)) :
    Fin 2 ↪ HypercubeVertex n where
  toFun r :=
    flipCoordinate (zeroVertex n) (distantPairEmbedding hn i r)
  inj' := by
    intro a b hab
    apply (distantPairEmbedding hn i).injective
    exact flipCoordinate_injective (zeroVertex n) hab

/-- One star centered at the corresponding two-basis vertex. -/
noncomputable def stableBasisDistantStarCopy
    (schedule : MatchingSchedule)
    (hstable : StableTailBasis schedule)
    {n : ℕ} (hn : 4 ≤ n)
    (i : Fin ((n + 1) / 2)) :
    (star 2).Copy (matchingScheduleCube schedule n) :=
  starCopy
    (twoBasisCenter
      (distantPairLeft hn i)
      (distantPairRight hn i))
    (distantZeroNeighborEmbedding hn i)
    (by
      intro r
      have hadj :=
        matchingScheduleCube_twoBasisCenter_adj
          schedule hstable
          (distantPairLeft hn i)
          (distantPairRight hn i)
          (distantPair_separated hn i)
      by_cases hr : r = 0
      · subst r
        simpa [distantZeroNeighborEmbedding] using hadj.1
      · have hr' : r = 1 := by
          apply Fin.ext
          omega
        subst r
        simpa [distantZeroNeighborEmbedding] using hadj.2)

/-- The long-distance stars cover the zero boundary with `ceil(n/2)` copies. -/
noncomputable def stableBasisK12IndexedBoundaryCover
    (schedule : MatchingSchedule)
    (hstable : StableTailBasis schedule)
    {n : ℕ} (hn : 4 ≤ n) :
    IndexedBoundaryCoverCertificate
      (matchingScheduleCube schedule n)
      (star 2)
      (zeroVertex n)
      ((n + 1) / 2) where
  copy := stableBasisDistantStarCopy schedule hstable hn
  anchorAvoided := by
    intro i w
    rcases w with center | leaf
    · have hcenter : center = 0 := Fin.eq_zero center
      subst center
      exact
        twoBasisCenter_ne_zero
          (distantPairLeft hn i)
          (distantPairRight hn i)
          (by
            apply Fin.ne_of_val_ne
            have := distantPair_separated hn i
            omega)
    · exact
        flipCoordinate_ne_self
          (zeroVertex n)
          (distantPairEmbedding hn i leaf)
  coversBoundary := by
    intro x hx
    have hxCube :
        (hypercube n).Adj (zeroVertex n) x := by
      exact
        (matchingScheduleCube_zero_adj_iff_hypercube_zero_adj
          schedule n x).mp hx
    obtain ⟨c, rfl⟩ :=
      exists_eq_flipCoordinate_of_hypercube_adj hxCube
    obtain ⟨i, hc | hc⟩ :=
      exists_distantPair_coordinate hn c
    · refine ⟨i, starLeaf (0 : Fin 2), ?_⟩
      simp [stableBasisDistantStarCopy,
        distantZeroNeighborEmbedding, hc]
    · refine ⟨i, starLeaf (1 : Fin 2), ?_⟩
      simp [stableBasisDistantStarCopy,
        distantZeroNeighborEmbedding, hc]

/-- Generic upper bound for every stable-tail-basis matching schedule. -/
theorem stableBasisMatchingScheduleK12_structureConnectivity_upper
    (schedule : MatchingSchedule)
    (hstable : StableTailBasis schedule) :
    ∀ (n : ℕ), 4 ≤ n →
      structureConnectivity
          (matchingScheduleCube schedule n) (star 2) ≤
        (((n + 1) / 2 : ℕ) : ℕ∞) := by
  intro n hn
  obtain ⟨F, hcut, hsize⟩ :=
    (stableBasisK12IndexedBoundaryCover
      schedule hstable hn).exists_cut
  exact structureConnectivity_le_of_cut_size_le F hcut hsize

/--
Machine-checked class theorem for every zero-anchored recursive matching
schedule satisfying stable-tail-basis.
-/
theorem stableBasisMatchingScheduleK12_structureConnectivity
    (schedule : MatchingSchedule)
    (hstable : StableTailBasis schedule) :
    ∀ (n : ℕ), 4 ≤ n →
      structureConnectivity
          (matchingScheduleCube schedule n) (star 2) =
        (((n + 1) / 2 : ℕ) : ℕ∞) := by
  intro n hn
  apply le_antisymm
  · exact
      stableBasisMatchingScheduleK12_structureConnectivity_upper
        schedule hstable n hn
  · exact
      matchingScheduleCubeK12_structureConnectivity_lower
        schedule n (by omega)

end TopoProof
