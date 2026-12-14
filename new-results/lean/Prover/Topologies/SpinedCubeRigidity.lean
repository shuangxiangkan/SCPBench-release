import Prover.Topologies.SpinedCube

open Set
open scoped SimpleGraph

namespace TopoProof

universe u v

/--
One side of an edge has a boundary vertex that cannot be paired by an edge
with the opposite side of the edge boundary.
-/
def HasRigidEdgeBoundaryWitness
    {V : Type u} (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ u : V,
    G.Adj x u ∧ u ≠ y ∧
      ∀ v : V, G.Adj y v → v ≠ x → ¬G.Adj u v

/-- Every oriented edge has a rigid boundary witness. -/
def EveryEdgeHasRigidBoundaryWitness
    {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ x y : V, G.Adj x y →
    HasRigidEdgeBoundaryWitness G x y

/--
At one recursive level an edge is already rigid, or the next matching twist
does not preserve it.
-/
def EdgeRigidOrTwistBreaks
    {V : Type u} (G : SimpleGraph V) (cross : V ≃ V) : Prop :=
  ∀ x y : V, G.Adj x y →
    HasRigidEdgeBoundaryWitness G x y ∨
      ¬G.Adj (cross x) (cross y)

/-- The recursive twist preserves the final coordinate. -/
theorem scheduledTwistEquiv_apply_last
    (schedule : TwistSchedule) (n : ℕ)
    (x : HypercubeVertex (n + 1)) :
    scheduledTwistEquiv schedule (n + 1) x (Fin.last n) =
      x (Fin.last n) := by
  change
    twistPrefix (schedule.width (n + 1))
        (schedule.disjoint (n + 1)) x (Fin.last n) =
      x (Fin.last n)
  apply twistPrefix_of_not_leading
  simp only [Fin.val_last]
  have hwidth := schedule.disjoint (n + 1)
  omega

/-- The final-coordinate edge survives in every scheduled twisted cube. -/
theorem twistedHypercube_adj_flipLast
    (schedule : TwistSchedule) :
    ∀ n : ℕ, ∀ x : HypercubeVertex (n + 1),
      (twistedHypercube schedule (n + 1)).Adj
        x (flipCoordinate x (Fin.last n)) := by
  intro n
  induction n with
  | zero =>
      intro x
      rw [← prependBit_head_tail x]
      have htail :
          tailBits x = zeroVertex 0 :=
        Subsingleton.elim _ _
      have hlast : (Fin.last 0 : Fin 1) = 0 := by
        apply Fin.ext
        rfl
      rw [htail, hlast, flipCoordinate_prependBit_zero]
      cases hx : x 0
      · apply
          (twistedHypercube_prependBit_adj_cross
            schedule 0 (zeroVertex 0) (zeroVertex 0)).mpr
        exact Subsingleton.elim _ _
      · rw [SimpleGraph.adj_comm]
        apply
          (twistedHypercube_prependBit_adj_cross
            schedule 0 (zeroVertex 0) (zeroVertex 0)).mpr
        exact Subsingleton.elim _ _
  | succ n ih =>
      intro x
      rw [← prependBit_head_tail x]
      have hlast :
          (Fin.last (n + 1) : Fin (n + 2)) =
            (Fin.last n).succ := by
        apply Fin.ext
        simp
      rw [hlast, flipCoordinate_prependBit_succ]
      apply
        (twistedHypercube_prependBit_adj_same
          schedule (n + 1) (x 0)
            (tailBits x)
            (flipCoordinate (tailBits x) (Fin.last n))).mpr
      exact ih (tailBits x)

/-- Flipping the final tail bit does not change coordinate zero of the width-two twist. -/
theorem spinedTwist_lastFlip_zero
    {m : ℕ} (hm : 4 ≤ m) (x : HypercubeVertex m) :
    scheduledTwistEquiv spinedCubeSchedule m x ⟨0, by omega⟩ =
      scheduledTwistEquiv spinedCubeSchedule m
        (flipCoordinate x ⟨m - 1, by omega⟩) ⟨0, by omega⟩ := by
  change
    twistPrefix (spinedCubeWidth m)
        (spinedCubeWidth_disjoint m) x ⟨0, by omega⟩ =
      twistPrefix (spinedCubeWidth m)
        (spinedCubeWidth_disjoint m)
          (flipCoordinate x ⟨m - 1, by omega⟩) ⟨0, by omega⟩
  simp only [spinedCubeWidth_of_four_le hm]
  let htwo : 2 * 2 ≤ m := by omega
  rw [
    twistPrefix_of_leading htwo x ⟨0, by omega⟩
      (by simp),
    twistPrefix_of_leading htwo
      (flipCoordinate x ⟨m - 1, by omega⟩)
        ⟨0, by omega⟩ (by simp),
  ]
  have hzero :
      (⟨0, by omega⟩ : Fin m) ≠
        (⟨m - 1, by omega⟩ : Fin m) := by
    apply Fin.ne_of_val_ne
    change 0 ≠ m - 1
    omega
  have hpartner :
      twistPartnerIndex htwo
          (⟨0, by omega⟩ : Fin m)
          (by simp) ≠
        (⟨m - 1, by omega⟩ : Fin m) := by
    apply Fin.ne_of_val_ne
    simp only [twistPartnerIndex_val]
    omega
  rw [
    flipCoordinate_of_ne x hzero,
    flipCoordinate_of_ne x hpartner,
  ]

/-- Flipping the final tail bit changes coordinate one of the width-two twist. -/
theorem spinedTwist_lastFlip_one_ne
    {m : ℕ} (hm : 4 ≤ m) (x : HypercubeVertex m) :
    scheduledTwistEquiv spinedCubeSchedule m x ⟨1, by omega⟩ ≠
      scheduledTwistEquiv spinedCubeSchedule m
        (flipCoordinate x ⟨m - 1, by omega⟩) ⟨1, by omega⟩ := by
  change
    twistPrefix (spinedCubeWidth m)
        (spinedCubeWidth_disjoint m) x ⟨1, by omega⟩ ≠
      twistPrefix (spinedCubeWidth m)
        (spinedCubeWidth_disjoint m)
          (flipCoordinate x ⟨m - 1, by omega⟩) ⟨1, by omega⟩
  simp only [spinedCubeWidth_of_four_le hm]
  let htwo : 2 * 2 ≤ m := by omega
  rw [
    twistPrefix_of_leading htwo x ⟨1, by omega⟩
      (by simp),
    twistPrefix_of_leading htwo
      (flipCoordinate x ⟨m - 1, by omega⟩)
        ⟨1, by omega⟩ (by simp),
  ]
  have hone :
      (⟨1, by omega⟩ : Fin m) ≠
        (⟨m - 1, by omega⟩ : Fin m) := by
    apply Fin.ne_of_val_ne
    simp only
    omega
  have hpartner :
      twistPartnerIndex htwo (⟨1, by omega⟩ : Fin m)
          (by simp) =
        (⟨m - 1, by omega⟩ : Fin m) := by
    apply Fin.ext
    simp only [twistPartnerIndex_val]
    omega
  rw [hpartner, flipCoordinate_of_ne x hone, flipCoordinate_self]
  cases x (⟨1, by omega⟩ : Fin m) <;>
    cases x (⟨m - 1, by omega⟩ : Fin m) <;>
    decide

/-- The width-two twist itself preserves the flipped final coordinate. -/
theorem spinedTwist_lastFlip_last_ne
    {m : ℕ} (hm : 4 ≤ m) (x : HypercubeVertex m) :
    scheduledTwistEquiv spinedCubeSchedule m x
        ⟨m - 1, by omega⟩ ≠
      scheduledTwistEquiv spinedCubeSchedule m
        (flipCoordinate x ⟨m - 1, by omega⟩)
          ⟨m - 1, by omega⟩ := by
  change
    twistPrefix (spinedCubeWidth m)
        (spinedCubeWidth_disjoint m) x
          ⟨m - 1, by omega⟩ ≠
      twistPrefix (spinedCubeWidth m)
        (spinedCubeWidth_disjoint m)
          (flipCoordinate x ⟨m - 1, by omega⟩)
            ⟨m - 1, by omega⟩
  simp only [spinedCubeWidth_of_four_le hm]
  let htwo : 2 * 2 ≤ m := by omega
  rw [
    twistPrefix_of_not_leading htwo x
      ⟨m - 1, by omega⟩ (by simp only; omega),
    twistPrefix_of_not_leading htwo
      (flipCoordinate x ⟨m - 1, by omega⟩)
        ⟨m - 1, by omega⟩ (by simp only; omega),
    flipCoordinate_self,
  ]
  cases x (⟨m - 1, by omega⟩ : Fin m) <;> decide

/--
For a width-two spined-cube matching, the image of the final-coordinate
edge is not an edge. This is the missing local quadrilateral at every new
recursive matching edge.
-/
theorem spinedTwist_lastFlip_not_adj_add_four
    (q : ℕ) (x : HypercubeVertex (q + 4)) :
    ¬(spinedCube (q + 4)).Adj
      (scheduledTwistEquiv spinedCubeSchedule (q + 4) x)
      (scheduledTwistEquiv spinedCubeSchedule (q + 4)
        (flipCoordinate x ⟨q + 3, by omega⟩)) := by
  let A :=
    scheduledTwistEquiv spinedCubeSchedule (q + 4) x
  let B :=
    scheduledTwistEquiv spinedCubeSchedule (q + 4)
      (flipCoordinate x ⟨q + 3, by omega⟩)
  have hhead : A 0 = B 0 := by
    simpa [A, B] using
      spinedTwist_lastFlip_zero (m := q + 4) (by omega) x
  have htailHead : tailBits A 0 ≠ tailBits B 0 := by
    simpa [A, B, tailBits] using
      spinedTwist_lastFlip_one_ne (m := q + 4) (by omega) x
  have hlast : A ⟨q + 3, by omega⟩ ≠
      B ⟨q + 3, by omega⟩ := by
    simpa [A, B] using
      spinedTwist_lastFlip_last_ne (m := q + 4) (by omega) x
  intro hAB
  have htailAdj :
      (spinedCube (q + 3)).Adj (tailBits A) (tailBits B) := by
    apply
      (twistedHypercube_prependBit_adj_same
        spinedCubeSchedule (q + 3) (A 0)
          (tailBits A) (tailBits B)).mp
    have hArepr :
        prependBit (A 0) (tailBits A) = A :=
      prependBit_head_tail A
    have hBrepr :
        prependBit (A 0) (tailBits B) = B := by
      rw [hhead]
      exact prependBit_head_tail B
    rw [hArepr, hBrepr]
    simpa only [spinedCube, Nat.add_assoc] using hAB
  have htailOpposite :
      tailBits B 0 = !(tailBits A 0) := by
    cases ha : tailBits A 0 <;>
      cases hb : tailBits B 0 <;>
      simp_all
  have hrestMatch :
      scheduledTwistEquiv spinedCubeSchedule (q + 2)
          (tailBits (tailBits A)) =
        tailBits (tailBits B) ∨
      scheduledTwistEquiv spinedCubeSchedule (q + 2)
          (tailBits (tailBits B)) =
        tailBits (tailBits A) := by
    cases ha : tailBits A 0
    · left
      apply
        (twistedHypercube_prependBit_adj_cross
          spinedCubeSchedule (q + 2)
            (tailBits (tailBits A))
            (tailBits (tailBits B))).mp
      have hArepr :
          prependBit false (tailBits (tailBits A)) =
            tailBits A := by
        rw [← ha]
        exact prependBit_head_tail (tailBits A)
      have hBrepr :
          prependBit true (tailBits (tailBits B)) =
            tailBits B := by
        have hb : tailBits B 0 = true := by
          simpa [ha] using htailOpposite
        rw [← hb]
        exact prependBit_head_tail (tailBits B)
      simpa [spinedCube, hArepr, hBrepr] using htailAdj
    · right
      apply
        (twistedHypercube_prependBit_adj_cross
          spinedCubeSchedule (q + 2)
            (tailBits (tailBits B))
            (tailBits (tailBits A))).mp
      have hArepr :
          prependBit true (tailBits (tailBits A)) =
            tailBits A := by
        rw [← ha]
        exact prependBit_head_tail (tailBits A)
      have hb : tailBits B 0 = false := by
        simpa [ha] using htailOpposite
      have hBrepr :
          prependBit false (tailBits (tailBits B)) =
            tailBits B := by
        rw [← hb]
        exact prependBit_head_tail (tailBits B)
      rw [SimpleGraph.adj_comm]
      simpa [spinedCube, hArepr, hBrepr] using htailAdj
  rcases hrestMatch with hrestMatch | hrestMatch
  · have hcoord :=
      congrFun hrestMatch (Fin.last (q + 1))
    rw [
      scheduledTwistEquiv_apply_last
        spinedCubeSchedule (q + 1) (tailBits (tailBits A)),
    ] at hcoord
    apply hlast
    have hindex :
        (Fin.last (q + 1)).succ.succ =
          (⟨q + 3, by omega⟩ : Fin (q + 4)) := by
      apply Fin.ext
      simp
    change
      A (Fin.last (q + 1)).succ.succ =
        B (Fin.last (q + 1)).succ.succ at hcoord
    rw [hindex] at hcoord
    exact hcoord
  · have hcoord :=
      congrFun hrestMatch (Fin.last (q + 1))
    rw [
      scheduledTwistEquiv_apply_last
        spinedCubeSchedule (q + 1) (tailBits (tailBits B)),
    ] at hcoord
    apply hlast
    symm
    have hindex :
        (Fin.last (q + 1)).succ.succ =
          (⟨q + 3, by omega⟩ : Fin (q + 4)) := by
      apply Fin.ext
      simp
    change
      B (Fin.last (q + 1)).succ.succ =
        A (Fin.last (q + 1)).succ.succ at hcoord
    rw [hindex] at hcoord
    exact hcoord

/-- Dimension-indexed form of the width-two mismatch lemma. -/
theorem spinedTwist_lastFlip_not_adj
    {m : ℕ} (hm : 4 ≤ m) (x : HypercubeVertex m) :
    ¬(spinedCube m).Adj
      (scheduledTwistEquiv spinedCubeSchedule m x)
      (scheduledTwistEquiv spinedCubeSchedule m
        (flipCoordinate x ⟨m - 1, by omega⟩)) := by
  obtain ⟨q, hq⟩ : ∃ q, m = q + 4 :=
    ⟨m - 4, by omega⟩
  subst m
  simpa using spinedTwist_lastFlip_not_adj_add_four q x

/-- Every scheduled prefix twist is an involution. -/
theorem scheduledTwistEquiv_involutive
    (schedule : TwistSchedule) (n : ℕ) :
    Function.Involutive (scheduledTwistEquiv schedule n) := by
  exact twistPrefix_involutive (schedule.disjoint n)

/--
Rigidity lifts through a recursive perfect-matching interconnection. An
internal edge either lifts an existing witness or uses its matching mate
after the twist breaks the edge. A matching edge uses an internal edge that
the twist fails to preserve.
-/
theorem recursiveInterconnect_everyEdgeRigid
    {V : Type u} (G : SimpleGraph V) (cross : V ≃ V)
    (hinvolutive : Function.Involutive cross)
    (hgood : EdgeRigidOrTwistBreaks G cross)
    (hmismatch :
      ∀ x : V, ∃ u : V,
        G.Adj x u ∧ ¬G.Adj (cross x) (cross u)) :
    EveryEdgeHasRigidBoundaryWitness
      (recursiveInterconnect G cross) := by
  intro a b hab
  rcases a with ⟨aTag, x⟩
  rcases b with ⟨bTag, y⟩
  cases aTag <;> cases bTag
  · have hxy : G.Adj x y := by
      simpa using hab
    rcases hgood x y hxy with
      ⟨u, hxu, huy, huRigid⟩ | hbroken
    · refine ⟨(false, u), by simpa, ?_, ?_⟩
      · intro h
        exact huy (congrArg Prod.snd h)
      · rintro ⟨vTag, v⟩ hyv hvx huv
        cases vTag
        · have hyvG : G.Adj y v := by simpa using hyv
          have huvG : G.Adj u v := by simpa using huv
          apply huRigid v hyvG
          · intro hv
            apply hvx
            simpa [hv]
          · exact huvG
        · have hyvCross : cross y = v := by simpa using hyv
          have huvCross : cross u = v := by simpa using huv
          apply huy
          apply cross.injective
          exact huvCross.trans hyvCross.symm
    · refine ⟨(true, cross x), by simp, by simp, ?_⟩
      rintro ⟨vTag, v⟩ hyv hvx huv
      cases vTag
      · have huvCross : cross v = cross x := by simpa using huv
        apply hvx
        apply Prod.ext
        · rfl
        · exact cross.injective huvCross
      · have hyvCross : cross y = v := by simpa using hyv
        have huvG : G.Adj (cross x) v := by simpa using huv
        exact hbroken (by simpa [hyvCross] using huvG)
  · have hcross : cross x = y := by
      simpa using hab
    obtain ⟨u, hxu, hbroken⟩ := hmismatch x
    refine ⟨(false, u), by simpa, by simp, ?_⟩
    rintro ⟨vTag, v⟩ hyv hvx huv
    cases vTag
    · have hyvCross : cross v = y := by simpa using hyv
      have hvEq : v = x := by
        apply cross.injective
        exact hyvCross.trans hcross.symm
      apply hvx
      simpa [hvEq]
    · have hyvG : G.Adj y v := by simpa using hyv
      have huvCross : cross u = v := by simpa using huv
      apply hbroken
      simpa [hcross, huvCross] using hyvG
  · have hcross : cross y = x := by
      simpa using hab
    obtain ⟨u, hxu, hbroken⟩ := hmismatch x
    refine ⟨(true, u), by simpa, by simp, ?_⟩
    rintro ⟨vTag, v⟩ hyv hvx huv
    cases vTag
    · have hyvG : G.Adj y v := by simpa using hyv
      have huvCross : cross v = u := by simpa using huv
      have hyEq : y = cross x := by
        calc
          y = cross (cross y) := (hinvolutive y).symm
          _ = cross x := by rw [hcross]
      have hvEq : v = cross u := by
        calc
          v = cross (cross v) := (hinvolutive v).symm
          _ = cross u := by rw [huvCross]
      apply hbroken
      simpa [hyEq, hvEq] using hyvG
    · have hyvCross : cross y = v := by simpa using hyv
      have hvEq : v = x := hyvCross.symm.trans hcross
      apply hvx
      simpa [hvEq]
  · have hxy : G.Adj x y := by
      simpa using hab
    rcases hgood x y hxy with
      ⟨u, hxu, huy, huRigid⟩ | hbroken
    · refine ⟨(true, u), by simpa, ?_, ?_⟩
      · intro h
        exact huy (congrArg Prod.snd h)
      · rintro ⟨vTag, v⟩ hyv hvx huv
        cases vTag
        · have hyvCross : cross v = y := by simpa using hyv
          have huvCross : cross v = u := by simpa using huv
          exact huy (huvCross.symm.trans hyvCross)
        · have hyvG : G.Adj y v := by simpa using hyv
          have huvG : G.Adj u v := by simpa using huv
          apply huRigid v hyvG
          · intro hv
            apply hvx
            simpa [hv]
          · exact huvG
    · refine ⟨(false, cross x), ?_, by simp, ?_⟩
      · simpa [hinvolutive x]
      · rintro ⟨vTag, v⟩ hyv hvx huv
        cases vTag
        · have hyvCross : cross v = y := by simpa using hyv
          have huvG : G.Adj (cross x) v := by simpa using huv
          have hvEq : v = cross y := by
            calc
              v = cross (cross v) := (hinvolutive v).symm
              _ = cross y := by rw [hyvCross]
          exact hbroken (by simpa [hvEq] using huvG)
        · have huvCross : cross (cross x) = v := by
            simpa using huv
          have hvEq : v = x := by
            simpa [hinvolutive x] using huvCross.symm
          apply hvx
          simpa [hvEq]

/-- Rigid edge-boundary witnesses are invariant under graph isomorphism. -/
theorem everyEdgeRigid_of_iso
    {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H)
    (hH : EveryEdgeHasRigidBoundaryWitness H) :
    EveryEdgeHasRigidBoundaryWitness G := by
  intro x y hxy
  obtain ⟨u, hxu, huy, huRigid⟩ :=
    hH (e x) (e y) (e.map_rel_iff.mpr hxy)
  refine ⟨e.symm u, ?_, ?_, ?_⟩
  · apply e.map_rel_iff.mp
    simpa using hxu
  · intro h
    apply huy
    simpa using congrArg e h
  · intro v hyv hvx huv
    apply huRigid (e v)
    · exact e.map_rel_iff.mpr hyv
    · intro h
      apply hvx
      exact e.injective h
    · have hmapped :
          H.Adj (e (e.symm u)) (e v) :=
        e.map_rel_iff.mpr huv
      simpa using hmapped

/-- Dimension-indexed final-coordinate edge in the spined cube. -/
theorem spinedCube_adj_flipLast
    {m : ℕ} (hm : 1 ≤ m) (x : HypercubeVertex m) :
    (spinedCube m).Adj x
      (flipCoordinate x ⟨m - 1, by omega⟩) := by
  obtain ⟨q, hq⟩ : ∃ q, m = q + 1 :=
    ⟨m - 1, by omega⟩
  subst m
  have hindex :
      (⟨q + 1 - 1, by omega⟩ : Fin (q + 1)) =
        Fin.last q := by
    apply Fin.ext
    simp
  rw [hindex]
  simpa [spinedCube] using
    twistedHypercube_adj_flipLast spinedCubeSchedule q x

/-- One recursive step converts the transition property into full rigidity. -/
theorem spinedCube_everyEdgeRigid_succ
    {m : ℕ} (hm : 4 ≤ m)
    (hgood :
      EdgeRigidOrTwistBreaks
        (spinedCube m)
        (scheduledTwistEquiv spinedCubeSchedule m)) :
    EveryEdgeHasRigidBoundaryWitness
      (spinedCube (m + 1)) := by
  let G := spinedCube m
  let cross := scheduledTwistEquiv spinedCubeSchedule m
  have hmismatch :
      ∀ x : HypercubeVertex m, ∃ u : HypercubeVertex m,
        G.Adj x u ∧ ¬G.Adj (cross x) (cross u) := by
    intro x
    let u :=
      flipCoordinate x (⟨m - 1, by omega⟩ : Fin m)
    refine ⟨u, ?_, ?_⟩
    · simpa [G, u] using spinedCube_adj_flipLast (by omega) x
    · simpa [G, cross, u] using
        spinedTwist_lastFlip_not_adj hm x
  have hrecursive :
      EveryEdgeHasRigidBoundaryWitness
        (recursiveInterconnect G cross) :=
    recursiveInterconnect_everyEdgeRigid
      G cross
      (scheduledTwistEquiv_involutive spinedCubeSchedule m)
      (by simpa [G, cross] using hgood)
      hmismatch
  exact
    everyEdgeRigid_of_iso
      (spinedCubeRecursiveIso m)
      (by simpa [G, cross] using hrecursive)

/-- Full rigidity immediately implies the transition property at the next level. -/
theorem edgeRigidOrTwistBreaks_of_everyEdgeRigid
    {V : Type u} {G : SimpleGraph V}
    (cross : V ≃ V)
    (hG : EveryEdgeHasRigidBoundaryWitness G) :
    EdgeRigidOrTwistBreaks G cross := by
  intro x y hxy
  exact Or.inl (hG x y hxy)

set_option maxHeartbeats 5000000 in
/--
The finite transition level: every edge of `SQ_4` is either already rigid or
is broken by the width-two matching used to construct `SQ_5`.
-/
theorem spinedCube_four_rigid_or_twist_breaks :
    EdgeRigidOrTwistBreaks
      (spinedCube 4)
      (scheduledTwistEquiv spinedCubeSchedule 4) := by
  unfold EdgeRigidOrTwistBreaks HasRigidEdgeBoundaryWitness
  letI : DecidableEq (HypercubeVertex 4) :=
    fun x y =>
      decidable_of_iff (∀ i, x i = y i)
        ⟨fun h => funext h, fun h i => congrFun h i⟩
  letI : DecidableRel (spinedCube 4).Adj :=
    twistedHypercubeDecidableAdj spinedCubeSchedule 4
  decide

/-- Every edge of every spined cube from dimension five onward is rigid. -/
theorem spinedCube_everyEdgeRigid_add_five :
    ∀ q : ℕ,
      EveryEdgeHasRigidBoundaryWitness
        (spinedCube (q + 5)) := by
  intro q
  induction q with
  | zero =>
      simpa using
        spinedCube_everyEdgeRigid_succ
          (m := 4) (by omega)
          spinedCube_four_rigid_or_twist_breaks
  | succ q ih =>
      have hgood :
          EdgeRigidOrTwistBreaks
            (spinedCube (q + 5))
            (scheduledTwistEquiv
              spinedCubeSchedule (q + 5)) :=
        edgeRigidOrTwistBreaks_of_everyEdgeRigid _ ih
      simpa [Nat.add_assoc] using
        spinedCube_everyEdgeRigid_succ
          (m := q + 5) (by omega) hgood

/-- Dimension-indexed rigidity theorem used by the exact `K_{1,1}` proof. -/
theorem spinedCube_everyEdgeRigid
    {n : ℕ} (hn : 5 ≤ n) :
    EveryEdgeHasRigidBoundaryWitness (spinedCube n) := by
  obtain ⟨q, hq⟩ : ∃ q, n = q + 5 :=
    ⟨n - 5, by omega⟩
  subst n
  exact spinedCube_everyEdgeRigid_add_five q

end TopoProof
