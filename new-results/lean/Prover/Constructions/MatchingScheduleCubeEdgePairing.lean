import Prover.Certificates.EdgePairing
import Prover.Constructions.MatchingScheduleCubeEdgeLower

namespace TopoProof

/-- Flipping one fixed coordinate, bundled as an equivalence. -/
def coordinateFlipEquiv {n : ℕ} (i : Fin n) :
    HypercubeVertex n ≃ HypercubeVertex n where
  toFun := fun x => flipCoordinate x i
  invFun := fun x => flipCoordinate x i
  left_inv := fun x => flipCoordinate_flipCoordinate_same x i
  right_inv := fun x => flipCoordinate_flipCoordinate_same x i

@[simp]
theorem coordinateFlipEquiv_apply {n : ℕ} (i : Fin n)
    (x : HypercubeVertex n) :
    coordinateFlipEquiv i x = flipCoordinate x i :=
  rfl

/--
When a recursive cross matching is the identity, toggling the leading bit is
an edge-pairing automorphism.
-/
noncomputable def matchingScheduleCubeLeadingEdgePairing
    (schedule : MatchingSchedule) (d : ℕ)
    (hcross : schedule.cross d = Equiv.refl _) :
    EdgePairingSymmetry (matchingScheduleCube schedule (d + 1)) := by
  refine
    { pair := coordinateFlipEquiv (0 : Fin (d + 1))
      involutive := fun x => flipCoordinate_flipCoordinate_same x 0
      pairedAdj := ?_
      mapAdj_iff := ?_ }
  · intro x
    rw [← prependBit_head_tail x]
    cases htag : x 0
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_zero
      ]
      apply
        (matchingScheduleCube_prependBit_adj_cross
          schedule d _ _).mpr
      simp [matchingScheduleEquiv, hcross]
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_zero
      ]
      rw [SimpleGraph.adj_comm]
      apply
        (matchingScheduleCube_prependBit_adj_cross
          schedule d _ _).mpr
      simp [matchingScheduleEquiv, hcross]
  · intro x y
    rw [← prependBit_head_tail x, ← prependBit_head_tail y]
    have htruefalse (a b : HypercubeVertex d) :
        (matchingScheduleCube schedule (d + 1)).Adj
            (prependBit true a) (prependBit false b) ↔
          schedule.cross d b = a := by
      rw [SimpleGraph.adj_comm]
      simpa [matchingScheduleEquiv] using
        matchingScheduleCube_prependBit_adj_cross
          schedule d b a
    cases hx : x 0 <;> cases hy : y 0
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_zero,
        matchingScheduleCube_prependBit_adj_same
      ]
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_zero,
        Bool.not_false,
        Bool.not_true,
        matchingScheduleCube_prependBit_adj_cross
      ]
      rw [htruefalse]
      simp [matchingScheduleEquiv, hcross, eq_comm]
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_zero,
        Bool.not_false,
        Bool.not_true,
        matchingScheduleCube_prependBit_adj_cross,
        htruefalse
      ]
      simp [matchingScheduleEquiv, hcross, eq_comm]
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_zero,
        matchingScheduleCube_prependBit_adj_same
      ]

/--
Lift a coordinate pairing through one recursive level. The new cross
matching only needs to commute with that coordinate flip.
-/
noncomputable def matchingScheduleCubeLiftCoordinateEdgePairing
    (schedule : MatchingSchedule) (n : ℕ) (j : Fin n)
    (C : EdgePairingSymmetry (matchingScheduleCube schedule n))
    (hpair : C.pair = coordinateFlipEquiv j)
    (hcommute :
      ∀ x, schedule.cross n (flipCoordinate x j) =
        flipCoordinate (schedule.cross n x) j) :
    EdgePairingSymmetry (matchingScheduleCube schedule (n + 1)) := by
  refine
    { pair := coordinateFlipEquiv j.succ
      involutive := fun x =>
        flipCoordinate_flipCoordinate_same x j.succ
      pairedAdj := ?_
      mapAdj_iff := ?_ }
  · intro x
    rw [← prependBit_head_tail x]
    simp only [
      coordinateFlipEquiv_apply,
      flipCoordinate_prependBit_succ,
      matchingScheduleCube_prependBit_adj_same
    ]
    have h := C.pairedAdj (tailBits x)
    rw [hpair] at h
    exact h
  · intro x y
    rw [← prependBit_head_tail x, ← prependBit_head_tail y]
    have htruefalse (a b : HypercubeVertex n) :
        (matchingScheduleCube schedule (n + 1)).Adj
            (prependBit true a) (prependBit false b) ↔
          schedule.cross n b = a := by
      rw [SimpleGraph.adj_comm]
      simpa [matchingScheduleEquiv] using
        matchingScheduleCube_prependBit_adj_cross
          schedule n b a
    cases hx : x 0 <;> cases hy : y 0
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_succ,
        matchingScheduleCube_prependBit_adj_same
      ]
      have h := C.mapAdj_iff (tailBits x) (tailBits y)
      rw [hpair] at h
      exact h
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_succ,
        matchingScheduleCube_prependBit_adj_cross
      ]
      change
        schedule.cross n
            (flipCoordinate (tailBits x) j) =
            flipCoordinate (tailBits y) j ↔
          schedule.cross n (tailBits x) = tailBits y
      rw [hcommute]
      exact (coordinateFlipEquiv j).injective.eq_iff
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_succ,
        htruefalse
      ]
      change
        schedule.cross n
            (flipCoordinate (tailBits y) j) =
            flipCoordinate (tailBits x) j ↔
          schedule.cross n (tailBits y) = tailBits x
      rw [hcommute]
      exact (coordinateFlipEquiv j).injective.eq_iff
    · simp only [
        coordinateFlipEquiv_apply,
        flipCoordinate_prependBit_succ,
        matchingScheduleCube_prependBit_adj_same
      ]
      have h := C.mapAdj_iff (tailBits x) (tailBits y)
      rw [hpair] at h
      exact h

/--
Class interface for a matching-schedule cube carrying an automorphic edge
pairing from some dimension onward.
-/
structure MatchingScheduleEdgePairingClass
    (schedule : MatchingSchedule) where
  minDimension : ℕ
  pairing :
    ∀ n, minDimension ≤ n →
      EdgePairingSymmetry (matchingScheduleCube schedule n)

/--
The reusable upper-bound interface exposed to the automated prover. The
pairing orbits cover the boundary of one surviving edge with `n - 1`
`K_{1,1}` copies.
-/
theorem matchingScheduleEdgePairingK11_upper_cut
    {schedule : MatchingSchedule}
    (edgeClass : MatchingScheduleEdgePairingClass schedule) :
    ∀ n, edgeClass.minDimension ≤ n → 3 ≤ n →
      ∃ F : StructureFamily
          (matchingScheduleCube schedule n) (star 1),
        F.IsCut ∧ F.size ≤ n - 1 := by
  classical
  intro n hclass hn
  let C := edgeClass.pairing n hclass
  have hdegree :
      (matchingScheduleCube schedule n).degree (zeroVertex n) = n :=
    matchingScheduleCube_degree schedule _ _
  have hroom :
      2 * (matchingScheduleCube schedule n).degree (zeroVertex n) <
        Fintype.card (HypercubeVertex n) := by
    rw [hdegree, card_hypercubeVertex]
    exact two_mul_lt_two_pow_of_three_le _ hn
  refine
    ⟨C.boundaryFamily (zeroVertex n),
      (C.boundaryCoverCertificate (zeroVertex n) hroom).isCut,
      ?_⟩
  simpa [hdegree] using
    C.boundaryFamily_size_le (zeroVertex n)

/--
Class theorem: a matching-schedule cube with an edge-pairing symmetry has
`K_{1,1}` structure connectivity `n - 1`.
-/
theorem matchingScheduleEdgePairingK11_structureConnectivity
    {schedule : MatchingSchedule}
    (edgeClass : MatchingScheduleEdgePairingClass schedule) :
    ∀ n, edgeClass.minDimension ≤ n → 3 ≤ n →
      structureConnectivity
          (matchingScheduleCube schedule n) (star 1) =
        (((n - 1 : ℕ) : ℕ∞)) := by
  intro n hclass hn
  let C := edgeClass.pairing n hclass
  apply le_antisymm
  · have hdegree :
        (matchingScheduleCube schedule n).degree (zeroVertex n) = n :=
      matchingScheduleCube_degree schedule _ _
    have hroom :
        2 * (matchingScheduleCube schedule n).degree (zeroVertex n) <
          Fintype.card (HypercubeVertex n) := by
      rw [hdegree, card_hypercubeVertex]
      exact two_mul_lt_two_pow_of_three_le _ hn
    simpa [hdegree] using
      C.structureConnectivity_upper (zeroVertex n) hroom
  · exact
      matchingScheduleCubeK11_structureConnectivity_lower
        schedule n hn

end TopoProof
