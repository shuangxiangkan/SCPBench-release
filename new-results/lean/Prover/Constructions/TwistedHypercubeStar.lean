import Prover.Certificates.BoundaryCover
import Prover.Connectivity.Basic
import Prover.Structures.Star
import Prover.Topologies.PaperTwistedHypercube

namespace TopoProof

/--
The first coordinate of the `i`th adjacent pair in dimension `d + 1`.
Normally the pairs are `(2i, 2i + 1)`. In odd dimension, the final coordinate
is paired with its predecessor, so the last pair overlaps the preceding one.
-/
def adjacentPairStart {d : ℕ} (hd : 1 ≤ d)
    (i : Fin (((d + 1) + 1) / 2)) : Fin d :=
  if h : 2 * i + 1 < d + 1 then
    ⟨2 * i, by omega⟩
  else
    ⟨d - 1, by omega⟩

/-- Every coordinate belongs to one of the selected adjacent pairs. -/
theorem exists_adjacentPair_coordinate {d : ℕ} (hd : 1 ≤ d)
    (c : Fin (d + 1)) :
    ∃ i : Fin (((d + 1) + 1) / 2),
      c = (adjacentPairStart hd i).castSucc ∨
        c = (adjacentPairStart hd i).succ := by
  let i : Fin (((d + 1) + 1) / 2) := ⟨c / 2, by omega⟩
  refine ⟨i, ?_⟩
  by_cases hpair : 2 * ((c : ℕ) / 2) + 1 < d + 1
  · by_cases heven : 2 * ((c : ℕ) / 2) = (c : ℕ)
    · left
      apply Fin.ext
      change (c : ℕ) = (adjacentPairStart hd i).val
      rw [adjacentPairStart, dif_pos (by simpa [i] using hpair)]
      exact heven.symm
    · right
      have hodd : 2 * ((c : ℕ) / 2) + 1 = (c : ℕ) := by
        omega
      apply Fin.ext
      change (c : ℕ) = (adjacentPairStart hd i).val + 1
      rw [adjacentPairStart, dif_pos (by simpa [i] using hpair)]
      exact hodd.symm
  · right
    apply Fin.ext
    change (c : ℕ) = (adjacentPairStart hd i).val + 1
    rw [adjacentPairStart, dif_neg (by simpa [i] using hpair)]
    simp
    omega

/-- The two consecutive coordinates beginning at `start`. -/
def consecutiveCoordinateEmbedding {d : ℕ} (start : Fin d) :
    Fin 2 ↪ Fin (d + 1) where
  toFun i := if i = 0 then start.castSucc else start.succ
  inj' := by
    intro i j h
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · have hcoordinates : start.castSucc = start.succ := by
        simpa [hi, hj] using h
      have hvalues := congrArg Fin.val hcoordinates
      simp at hvalues
    · have hcoordinates : start.succ = start.castSucc := by
        simpa [hi, hj] using h
      have hvalues := congrArg Fin.val hcoordinates
      simp at hvalues
    · apply Fin.ext
      omega

@[simp]
theorem consecutiveCoordinateEmbedding_zero {d : ℕ} (start : Fin d) :
    consecutiveCoordinateEmbedding start 0 = start.castSucc := by
  simp [consecutiveCoordinateEmbedding]

@[simp]
theorem consecutiveCoordinateEmbedding_one {d : ℕ} (start : Fin d) :
    consecutiveCoordinateEmbedding start 1 = start.succ := by
  simp [consecutiveCoordinateEmbedding]

/-- The two selected neighbors of the all-zero vertex. -/
def consecutiveZeroNeighborEmbedding {d : ℕ} (start : Fin d) :
    Fin 2 ↪ HypercubeVertex (d + 1) where
  toFun i :=
    flipCoordinate (zeroVertex (d + 1))
      (consecutiveCoordinateEmbedding start i)
  inj' := by
    intro i j h
    apply (consecutiveCoordinateEmbedding start).injective
    exact flipCoordinate_injective (zeroVertex (d + 1)) h

@[simp]
theorem consecutiveZeroNeighborEmbedding_zero
    {d : ℕ} (start : Fin d) :
    consecutiveZeroNeighborEmbedding start 0 =
      flipCoordinate (zeroVertex (d + 1)) start.castSucc := by
  simp [consecutiveZeroNeighborEmbedding]

@[simp]
theorem consecutiveZeroNeighborEmbedding_one
    {d : ℕ} (start : Fin d) :
    consecutiveZeroNeighborEmbedding start 1 =
      flipCoordinate (zeroVertex (d + 1)) start.succ := by
  simp [consecutiveZeroNeighborEmbedding]

/--
The `K_{1,2}` whose leaves are two consecutive neighbors of zero and whose
center is the corresponding consecutive two-one vertex. The construction is
valid for every legal twist schedule.
-/
noncomputable def twistedHypercubeConsecutiveStarCopy
    (schedule : TwistSchedule) {d : ℕ} (start : Fin d) :
    (star 2).Copy (twistedHypercube schedule (d + 1)) :=
  starCopy
    (consecutiveBasisCenter d start)
    (consecutiveZeroNeighborEmbedding start)
    (by
      intro i
      have hadj :=
        twistedHypercube_consecutiveBasisCenter_adj
          schedule d start
      by_cases hi : i = 0
      · subst i
        exact hadj.1
      · have hi' : i = 1 := by
          apply Fin.ext
          omega
        subst i
        exact hadj.2)

@[simp]
theorem twistedHypercubeConsecutiveStarCopy_center
    (schedule : TwistSchedule) {d : ℕ} (start : Fin d) :
    twistedHypercubeConsecutiveStarCopy schedule start (starCenter 2) =
      consecutiveBasisCenter d start := by
  rfl

@[simp]
theorem twistedHypercubeConsecutiveStarCopy_leaf
    (schedule : TwistSchedule) {d : ℕ} (start : Fin d) (i : Fin 2) :
    twistedHypercubeConsecutiveStarCopy schedule start (starLeaf i) =
      consecutiveZeroNeighborEmbedding start i := by
  rfl

/-- No vertex of a consecutive star copy is the all-zero anchor. -/
theorem twistedHypercubeConsecutiveStarCopy_avoids_zero
    (schedule : TwistSchedule) {d : ℕ} (start : Fin d)
    (w : Fin 1 ⊕ Fin 2) :
    twistedHypercubeConsecutiveStarCopy schedule start w ≠
      zeroVertex (d + 1) := by
  rcases w with center | leaf
  · have hcenter : center = 0 := Fin.eq_zero center
    subst center
    change
      twistedHypercubeConsecutiveStarCopy schedule start (starCenter 2) ≠
        zeroVertex (d + 1)
    rw [twistedHypercubeConsecutiveStarCopy_center]
    exact consecutiveBasisCenter_ne_zero d start
  · change
      twistedHypercubeConsecutiveStarCopy schedule start (starLeaf leaf) ≠
        zeroVertex (d + 1)
    rw [twistedHypercubeConsecutiveStarCopy_leaf]
    exact
      flipCoordinate_ne_self
        (zeroVertex (d + 1))
        (consecutiveCoordinateEmbedding start leaf)

/-- The `i`th star in the canonical zero-boundary cover. -/
noncomputable def pairedTwistedHypercubeStarCopy
    (schedule : TwistSchedule) {d : ℕ} (hd : 1 ≤ d)
    (i : Fin (((d + 1) + 1) / 2)) :
    (star 2).Copy (twistedHypercube schedule (d + 1)) :=
  twistedHypercubeConsecutiveStarCopy schedule
    (adjacentPairStart hd i)

/--
The paired-star construction packaged directly as the generic indexed
boundary-cover certificate.
-/
noncomputable def twistedHypercubeK12IndexedBoundaryCover
    (schedule : TwistSchedule) {d : ℕ} (hd : 1 ≤ d) :
    IndexedBoundaryCoverCertificate
      (twistedHypercube schedule (d + 1))
      (star 2)
      (zeroVertex (d + 1))
      (((d + 1) + 1) / 2) where
  copy := pairedTwistedHypercubeStarCopy schedule hd
  anchorAvoided := by
    intro i w
    exact
      twistedHypercubeConsecutiveStarCopy_avoids_zero schedule
        (adjacentPairStart hd i) w
  coversBoundary := by
    intro x hx
    have hxCube :
        (hypercube (d + 1)).Adj (zeroVertex (d + 1)) x := by
      apply
        (twistedHypercube_zero_adj_iff_hypercube_zero_adj
          schedule (d + 1) x).mp
      exact hx
    obtain ⟨c, rfl⟩ :=
      exists_eq_flipCoordinate_of_hypercube_adj hxCube
    obtain ⟨i, hc | hc⟩ :=
      exists_adjacentPair_coordinate hd c
    · refine ⟨i, starLeaf (0 : Fin 2), ?_⟩
      simp [pairedTwistedHypercubeStarCopy, hc]
    · refine ⟨i, starLeaf (1 : Fin 2), ?_⟩
      simp [pairedTwistedHypercubeStarCopy, hc]

/-- Parameterized indexed certificate expected by the proof compiler. -/
theorem twistedHypercubeK12_indexed_boundary_cover
    (schedule : TwistSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      ∃ anchor : HypercubeVertex n,
        Nonempty
          (IndexedBoundaryCoverCertificate
            (twistedHypercube schedule n)
            (star 2)
            anchor
            ((n + 1) / 2)) := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  exact
    ⟨zeroVertex (d + 1),
      ⟨twistedHypercubeK12IndexedBoundaryCover schedule (by omega)⟩⟩

/-- Fully checked upper-cut obligation for every scheduled twisted cube. -/
theorem twistedHypercubeK12_upper_cut
    (schedule : TwistSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      ∃ F : StructureFamily
          (twistedHypercube schedule n) (star 2),
        F.IsCut ∧ F.size ≤ (n + 1) / 2 := by
  intro n hn
  obtain ⟨_anchor, ⟨certificate⟩⟩ :=
    twistedHypercubeK12_indexed_boundary_cover schedule n hn
  exact certificate.exists_cut

/-- The resulting structure-connectivity upper bound. -/
theorem twistedHypercubeK12_structureConnectivity_upper
    (schedule : TwistSchedule) :
    ∀ (n : ℕ), 3 ≤ n →
      structureConnectivity
          (twistedHypercube schedule n) (star 2) ≤
        (((n + 1) / 2 : ℕ) : ℕ∞) := by
  intro n hn
  obtain ⟨F, hcut, hsize⟩ :=
    twistedHypercubeK12_upper_cut schedule n hn
  exact structureConnectivity_le_of_cut_size_le F hcut hsize

/-! Paper-schedule compatibility aliases retained for registry consumers. -/

noncomputable def paperTwistedHypercubeConsecutiveStarCopy
    {d : ℕ} (start : Fin d) :
    (star 2).Copy (paperTwistedHypercube (d + 1)) := by
  change
    (star 2).Copy
      (twistedHypercube paperTwistSchedule (d + 1))
  exact
    twistedHypercubeConsecutiveStarCopy paperTwistSchedule start

theorem paperTwistedHypercubeK12_indexed_boundary_cover :
    ∀ (n : ℕ), 3 ≤ n →
      ∃ anchor : HypercubeVertex n,
        Nonempty
          (IndexedBoundaryCoverCertificate
            (paperTwistedHypercube n)
            (star 2)
            anchor
            ((n + 1) / 2)) := by
  simpa [paperTwistedHypercube] using
    twistedHypercubeK12_indexed_boundary_cover paperTwistSchedule

theorem paperTwistedHypercubeK12_upper_cut :
    ∀ (n : ℕ), 3 ≤ n →
      ∃ F : StructureFamily
          (paperTwistedHypercube n) (star 2),
        F.IsCut ∧ F.size ≤ (n + 1) / 2 := by
  simpa [paperTwistedHypercube] using
    twistedHypercubeK12_upper_cut paperTwistSchedule

theorem paperTwistedHypercubeK12_structureConnectivity_upper :
    ∀ (n : ℕ), 3 ≤ n →
      structureConnectivity
          (paperTwistedHypercube n) (star 2) ≤
        (((n + 1) / 2 : ℕ) : ℕ∞) := by
  simpa [paperTwistedHypercube] using
    twistedHypercubeK12_structureConnectivity_upper paperTwistSchedule

end TopoProof
