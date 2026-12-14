import Prover.Certificates.SmallComponent
import Prover.Topologies.TwistedHypercubeConnectivity

open Set
open scoped SimpleGraph

namespace TopoProof

/-- There are more tail vertices than two closed neighborhoods can cover. -/
theorem two_mul_add_two_lt_two_pow_of_four_le :
    ∀ m : ℕ, 4 ≤ m → 2 * m + 2 < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      rw [pow_succ]
      omega

/--
If exactly `m` vertices are deleted from an `m`-regular twisted cube and a
surviving vertex is isolated, the deleted set is precisely its neighborhood.
-/
theorem twistedFaults_eq_neighborSet_of_isolated
    (schedule : TwistSchedule) {m : ℕ}
    (D : Set (HypercubeVertex m)) (hD : D.ncard = m)
    (x : ↥(Dᶜ))
    (hisolated :
      ∀ y : ↥(Dᶜ),
        ¬(SimpleGraph.induce Dᶜ
          (twistedHypercube schedule m)).Adj x y) :
    D = (twistedHypercube schedule m).neighborSet x.1 := by
  classical
  let G := twistedHypercube schedule m
  have hneighborsSubset :
      (G.neighborSet x.1 : Set (HypercubeVertex m)) ⊆ D := by
    intro y hxy
    by_contra hyD
    let y' : ↥(Dᶜ) := ⟨y, Set.mem_compl hyD⟩
    exact hisolated y'
      (SimpleGraph.induce_adj.mpr hxy)
  have hneighborCard :
      (G.neighborSet x.1 : Set (HypercubeVertex m)).ncard = m := by
    rw [
      ← Set.fintypeCard_eq_ncard,
      SimpleGraph.card_neighborSet_eq_degree,
    ]
    exact twistedHypercube_degree schedule m x.1
  have heq :
      (G.neighborSet x.1 : Set (HypercubeVertex m)) = D := by
    apply Set.eq_of_subset_of_ncard_le hneighborsSubset
    rw [hneighborCard, hD]
  exact heq.symm

/-- Embed a connected core of one half into the surviving full cube. -/
def prependTwistedCoreHom
    (schedule : TwistSchedule) {m : ℕ}
    (R : Set (HypercubeVertex (m + 1))) (b : Bool)
    (D : Set (HypercubeVertex m))
    (hfaults : twistedHalfFaults R b ⊆ D) :
    SimpleGraph.induce Dᶜ (twistedHypercube schedule m) →g
      SimpleGraph.induce Rᶜ
        (twistedHypercube schedule (m + 1)) where
  toFun x :=
    ⟨prependBit b x.1, by
      change prependBit b x.1 ∉ R
      intro hxR
      exact x.2 (hfaults hxR)⟩
  map_rel' := by
    intro x y hxy
    apply SimpleGraph.induce_adj.mpr
    exact
      (twistedHypercube_prependBit_adj_same
        schedule m b x.1 y.1).mpr
        (SimpleGraph.induce_adj.mp hxy)

/-- Reachability inside a half-core remains reachability in the full cube. -/
theorem twisted_reachable_inside_half_core
    (schedule : TwistSchedule) {m : ℕ}
    (R : Set (HypercubeVertex (m + 1))) (b : Bool)
    (D : Set (HypercubeVertex m))
    (hfaults : twistedHalfFaults R b ⊆ D)
    (hconnected :
      (SimpleGraph.induce Dᶜ
        (twistedHypercube schedule m)).Connected)
    (u v : HypercubeVertex m) (hu : u ∉ D) (hv : v ∉ D) :
    (SimpleGraph.induce Rᶜ
      (twistedHypercube schedule (m + 1))).Reachable
        ⟨prependBit b u, by
          change prependBit b u ∉ R
          intro huR
          exact hu (hfaults huR)⟩
        ⟨prependBit b v, by
          change prependBit b v ∉ R
          intro hvR
          exact hv (hfaults hvR)⟩ := by
  let u' : ↥(Dᶜ) := ⟨u, Set.mem_compl hu⟩
  let v' : ↥(Dᶜ) := ⟨v, Set.mem_compl hv⟩
  exact
    (hconnected u' v').map
      (prependTwistedCoreHom schedule R b D hfaults)

/-- A lower-half anchor is isolated when all of its internal and cross neighbors fail. -/
theorem twisted_false_anchor_isolated
    (schedule : TwistSchedule) {m : ℕ}
    (R : Set (HypercubeVertex (m + 1)))
    (x : ↥((twistedHalfFaults R false)ᶜ))
    (hinternal :
      twistedHalfFaults R false =
        (twistedHypercube schedule m).neighborSet x.1)
    (hcross :
      scheduledTwistEquiv schedule m x.1 ∈
        twistedHalfFaults R true) :
    ∀ y : ↥(Rᶜ),
      ¬(SimpleGraph.induce Rᶜ
        (twistedHypercube schedule (m + 1))).Adj
          ⟨prependBit false x.1, x.2⟩ y := by
  intro y hxy
  have hxyHost := SimpleGraph.induce_adj.mp hxy
  cases hy : y.1 0
  · have hyrepr :
        prependBit false (tailBits y.1) = y.1 := by
      rw [← hy]
      exact prependBit_head_tail y.1
    have htailAdj :
        (twistedHypercube schedule m).Adj x.1 (tailBits y.1) := by
      apply
        (twistedHypercube_prependBit_adj_same
          schedule m false x.1 (tailBits y.1)).mp
      simpa [hyrepr] using hxyHost
    have htailFault :
        tailBits y.1 ∈ twistedHalfFaults R false := by
      rw [hinternal]
      exact htailAdj
    exact y.2 (by
      rw [← hyrepr]
      exact htailFault)
  · have hyrepr :
        prependBit true (tailBits y.1) = y.1 := by
      rw [← hy]
      exact prependBit_head_tail y.1
    have htail :
        scheduledTwistEquiv schedule m x.1 =
          tailBits y.1 := by
      apply
        (twistedHypercube_prependBit_adj_cross
          schedule m x.1 (tailBits y.1)).mp
      simpa [hyrepr] using hxyHost
    exact y.2 (by
      rw [← hyrepr]
      change tailBits y.1 ∈ twistedHalfFaults R true
      rwa [← htail])

/-- An upper-half anchor is isolated when all of its internal and cross neighbors fail. -/
theorem twisted_true_anchor_isolated
    (schedule : TwistSchedule) {m : ℕ}
    (R : Set (HypercubeVertex (m + 1)))
    (x : ↥((twistedHalfFaults R true)ᶜ))
    (hinternal :
      twistedHalfFaults R true =
        (twistedHypercube schedule m).neighborSet x.1)
    (hcross :
      (scheduledTwistEquiv schedule m).symm x.1 ∈
        twistedHalfFaults R false) :
    ∀ y : ↥(Rᶜ),
      ¬(SimpleGraph.induce Rᶜ
        (twistedHypercube schedule (m + 1))).Adj
          ⟨prependBit true x.1, x.2⟩ y := by
  intro y hxy
  have hxyHost := SimpleGraph.induce_adj.mp hxy
  cases hy : y.1 0
  · have hyrepr :
        prependBit false (tailBits y.1) = y.1 := by
      rw [← hy]
      exact prependBit_head_tail y.1
    have htail :
        scheduledTwistEquiv schedule m (tailBits y.1) =
          x.1 := by
      apply
        (twistedHypercube_prependBit_adj_cross
          schedule m (tailBits y.1) x.1).mp
      rw [SimpleGraph.adj_comm]
      simpa [hyrepr] using hxyHost
    have htailEq :
        tailBits y.1 =
          (scheduledTwistEquiv schedule m).symm x.1 := by
      rw [← htail]
      simp
    exact y.2 (by
      rw [← hyrepr]
      change tailBits y.1 ∈ twistedHalfFaults R false
      rwa [htailEq])
  · have hyrepr :
        prependBit true (tailBits y.1) = y.1 := by
      rw [← hy]
      exact prependBit_head_tail y.1
    have htailAdj :
        (twistedHypercube schedule m).Adj x.1 (tailBits y.1) := by
      apply
        (twistedHypercube_prependBit_adj_same
          schedule m true x.1 (tailBits y.1)).mp
      simpa [hyrepr] using hxyHost
    have htailFault :
        tailBits y.1 ∈ twistedHalfFaults R true := by
      rw [hinternal]
      exact htailAdj
    exact y.2 (by
      rw [← hyrepr]
      exact htailFault)

/--
Once all internal neighbors of a lower-half anchor are deleted, its only
possible surviving neighbor is its recursive matching mate.
-/
theorem twisted_false_anchor_surviving_neighbor_eq
    (schedule : TwistSchedule) {m : ℕ}
    (R : Set (HypercubeVertex (m + 1)))
    (x : ↥((twistedHalfFaults R false)ᶜ))
    (hinternal :
      twistedHalfFaults R false =
        (twistedHypercube schedule m).neighborSet x.1)
    (y : ↥(Rᶜ))
    (hxy :
      (SimpleGraph.induce Rᶜ
        (twistedHypercube schedule (m + 1))).Adj
          ⟨prependBit false x.1, x.2⟩ y) :
    y.1 =
      prependBit true
        (scheduledTwistEquiv schedule m x.1) := by
  have hxyHost := SimpleGraph.induce_adj.mp hxy
  cases hy : y.1 0
  · have hyrepr :
        prependBit false (tailBits y.1) = y.1 := by
      rw [← hy]
      exact prependBit_head_tail y.1
    have htailAdj :
        (twistedHypercube schedule m).Adj x.1 (tailBits y.1) := by
      apply
        (twistedHypercube_prependBit_adj_same
          schedule m false x.1 (tailBits y.1)).mp
      simpa [hyrepr] using hxyHost
    have htailFault :
        tailBits y.1 ∈ twistedHalfFaults R false := by
      rw [hinternal]
      exact htailAdj
    exact False.elim (y.2 (by
      rw [← hyrepr]
      exact htailFault))
  · have hyrepr :
        prependBit true (tailBits y.1) = y.1 := by
      rw [← hy]
      exact prependBit_head_tail y.1
    have htail :
        scheduledTwistEquiv schedule m x.1 =
          tailBits y.1 := by
      apply
        (twistedHypercube_prependBit_adj_cross
          schedule m x.1 (tailBits y.1)).mp
      simpa [hyrepr] using hxyHost
    rw [← hyrepr, ← htail]

/--
Once all internal neighbors of an upper-half anchor are deleted, its only
possible surviving neighbor is its recursive matching mate.
-/
theorem twisted_true_anchor_surviving_neighbor_eq
    (schedule : TwistSchedule) {m : ℕ}
    (R : Set (HypercubeVertex (m + 1)))
    (x : ↥((twistedHalfFaults R true)ᶜ))
    (hinternal :
      twistedHalfFaults R true =
        (twistedHypercube schedule m).neighborSet x.1)
    (y : ↥(Rᶜ))
    (hxy :
      (SimpleGraph.induce Rᶜ
        (twistedHypercube schedule (m + 1))).Adj
          ⟨prependBit true x.1, x.2⟩ y) :
    y.1 =
      prependBit false
        ((scheduledTwistEquiv schedule m).symm x.1) := by
  have hxyHost := SimpleGraph.induce_adj.mp hxy
  cases hy : y.1 0
  · have hyrepr :
        prependBit false (tailBits y.1) = y.1 := by
      rw [← hy]
      exact prependBit_head_tail y.1
    have htail :
        scheduledTwistEquiv schedule m (tailBits y.1) =
          x.1 := by
      apply
        (twistedHypercube_prependBit_adj_cross
          schedule m (tailBits y.1) x.1).mp
      rw [SimpleGraph.adj_comm]
      simpa [hyrepr] using hxyHost
    have htailEq :
        tailBits y.1 =
          (scheduledTwistEquiv schedule m).symm x.1 := by
      rw [← htail]
      simp
    rw [← hyrepr, htailEq]
  · have hyrepr :
        prependBit true (tailBits y.1) = y.1 := by
      rw [← hy]
      exact prependBit_head_tail y.1
    have htailAdj :
        (twistedHypercube schedule m).Adj x.1 (tailBits y.1) := by
      apply
        (twistedHypercube_prependBit_adj_same
          schedule m true x.1 (tailBits y.1)).mp
      simpa [hyrepr] using hxyHost
    have htailFault :
        tailBits y.1 ∈ twistedHalfFaults R true := by
      rw [hinternal]
      exact htailAdj
    exact False.elim (y.2 (by
      rw [← hyrepr]
      exact htailFault))

/--
Deleting a vertex together with all of its neighbors leaves a connected core
in every scheduled twisted cube of dimension at least four.
-/
theorem twistedHypercube_connected_outside_closedNeighborhood
    (schedule : TwistSchedule) {m : ℕ} (hm : 4 ≤ m)
    (x : HypercubeVertex m) :
    (SimpleGraph.induce
      ((closedNeighborhoodFinset
        (twistedHypercube schedule m) x : Set _)ᶜ)
      (twistedHypercube schedule m)).Connected := by
  classical
  let G := twistedHypercube schedule m
  let D : Set (HypercubeVertex m) :=
    closedNeighborhoodFinset G x
  have hDcard : D.ncard = m + 1 := by
    rw [Set.ncard_coe_finset]
    exact card_closedNeighborhoodFinset G x
      |>.trans (congrArg (fun k => k + 1)
        (twistedHypercube_degree schedule m x))
  have hDsmall : D.ncard < 2 * m - 2 := by omega
  rcases
      twistedHypercube_connected_or_exists_isolated_after_few_deletions
        schedule (by omega) D hDsmall with
    hconnected | ⟨y, hyIsolated⟩
  · simpa [D, G] using hconnected
  · exfalso
    have hyNotD : y.1 ∉ D :=
      (Set.mem_compl_iff D y.1).mp y.2
    have hyNeX : y.1 ≠ x := by
      intro h
      apply hyNotD
      rw [h]
      change x ∈ closedNeighborhoodFinset G x
      simp
    have hyNotAdjX : ¬G.Adj y.1 x := by
      intro hyx
      apply hyNotD
      change y.1 ∈ closedNeighborhoodFinset G x
      rw [mem_closedNeighborhoodFinset_iff]
      exact Or.inr hyx.symm
    let commonInjection :
        G.neighborSet y.1 ↪ G.commonNeighbors x y.1 :=
      { toFun := fun z =>
          ⟨z.1, by
            have hyz : G.Adj y.1 z.1 := z.2
            have hzD : z.1 ∈ D := by
              by_contra hzNotD
              let z' : ↥(Dᶜ) :=
                ⟨z.1, Set.mem_compl hzNotD⟩
              exact hyIsolated z'
                (SimpleGraph.induce_adj.mpr hyz)
            change z.1 ∈ closedNeighborhoodFinset G x at hzD
            rw [mem_closedNeighborhoodFinset_iff] at hzD
            rcases hzD with hzx | hxz
            · exact False.elim (hyNotAdjX (hzx ▸ hyz))
            · exact ⟨hxz, hyz⟩⟩
        inj' := by
          intro z w h
          apply Subtype.ext
          exact
            congrArg
              (fun q : G.commonNeighbors x y.1 => q.1) h }
    have hlower :
        m ≤ Fintype.card (G.commonNeighbors x y.1) := by
      calc
        m = G.degree y.1 :=
          (twistedHypercube_degree schedule m y.1).symm
        _ = Fintype.card (G.neighborSet y.1) := by
          rw [SimpleGraph.card_neighborSet_eq_degree]
        _ ≤ Fintype.card (G.commonNeighbors x y.1) :=
          Fintype.card_le_of_injective
            commonInjection commonInjection.injective
    have hupper :
        Fintype.card (G.commonNeighbors x y.1) ≤ 2 :=
      twistedHypercube_commonNeighbors_card_le_two
        schedule m x y.1 hyNeX.symm
    omega

/--
Two closed neighborhoods cannot block every recursive matching edge once the
tail dimension is at least four.
-/
theorem exists_twisted_matching_outside_closedNeighborhoods
    (schedule : TwistSchedule) {m : ℕ} (hm : 4 ≤ m)
    (x₀ x₁ : HypercubeVertex m) :
    ∃ z : HypercubeVertex m,
      z ∉
        (closedNeighborhoodFinset
          (twistedHypercube schedule m) x₀ :
            Set (HypercubeVertex m)) ∧
      scheduledTwistEquiv schedule m z ∉
        (closedNeighborhoodFinset
          (twistedHypercube schedule m) x₁ :
            Set (HypercubeVertex m)) := by
  classical
  let G := twistedHypercube schedule m
  let cross := scheduledTwistEquiv schedule m
  let D₀ : Set (HypercubeVertex m) :=
    closedNeighborhoodFinset G x₀
  let D₁ : Set (HypercubeVertex m) :=
    closedNeighborhoodFinset G x₁
  let matchedD₁ : Set (HypercubeVertex m) :=
    cross.symm '' D₁
  have hD₀card : D₀.ncard = m + 1 := by
    rw [Set.ncard_coe_finset]
    exact
      (card_closedNeighborhoodFinset G x₀).trans
        (congrArg (fun k => k + 1)
          (twistedHypercube_degree schedule m x₀))
  have hD₁card : D₁.ncard = m + 1 := by
    rw [Set.ncard_coe_finset]
    exact
      (card_closedNeighborhoodFinset G x₁).trans
        (congrArg (fun k => k + 1)
          (twistedHypercube_degree schedule m x₁))
  have hmatchedCard : matchedD₁.ncard = D₁.ncard :=
    Set.ncard_image_of_injective _ cross.symm.injective
  have hblockedCard :
      (D₀ ∪ matchedD₁).ncard <
        Nat.card (HypercubeVertex m) := by
    calc
      (D₀ ∪ matchedD₁).ncard ≤
          D₀.ncard + matchedD₁.ncard :=
        Set.ncard_union_le _ _
      _ = 2 * m + 2 := by
        rw [hmatchedCard, hD₀card, hD₁card]
        omega
      _ < 2 ^ m := two_mul_add_two_lt_two_pow_of_four_le m hm
      _ = Nat.card (HypercubeVertex m) := by
        rw [Nat.card_eq_fintype_card, card_hypercubeVertex]
  have hblockedNe : D₀ ∪ matchedD₁ ≠ Set.univ := by
    intro h
    rw [h, Set.ncard_univ] at hblockedCard
    exact Nat.lt_irrefl _ hblockedCard
  obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr hblockedNe
  have hzNot : z ∉ D₀ ∪ matchedD₁ :=
    (Set.mem_compl_iff (D₀ ∪ matchedD₁) z).mp hz
  refine ⟨z, ?_, ?_⟩
  · exact fun hzD₀ => hzNot (Or.inl hzD₀)
  · intro hcrossD₁
    apply hzNot
    apply Or.inr
    exact ⟨cross z, hcrossD₁, by simp [cross]⟩

/--
At the one-extra-connectivity threshold, a connected leading-bit half
forces every disconnected component outside it to have at most two
vertices.

The proof uses only regularity, triangle-freeness, the two-common-neighbor
bound, and the recursive perfect matching. It is therefore shared by every
twist schedule.
-/
theorem twistedHypercube_connected_or_small_component_of_connected_half
    (schedule : TwistSchedule) {m : ℕ}
    (R : Set (HypercubeVertex (m + 1))) (b : Bool)
    (hhalfConnected :
      (SimpleGraph.induce (twistedHalfFaults R b)ᶜ
        (twistedHypercube schedule m)).Connected)
    (hhalfCard : (twistedHalfFaults R b).ncard ≤ m)
    (hR : R.ncard ≤ 2 * m) :
    (SimpleGraph.induce Rᶜ
      (twistedHypercube schedule (m + 1))).Connected ∨
      Nonempty
        (AtMostTwoComponentWitness
          (SimpleGraph.induce Rᶜ
            (twistedHypercube schedule (m + 1)))) := by
  classical
  let Rb := twistedHalfFaults R b
  let host := twistedHypercube schedule (m + 1)
  let K := SimpleGraph.induce Rᶜ host
  let q : ↥(Rbᶜ) := Classical.choice hhalfConnected.nonempty
  let anchor : ↥(Rᶜ) :=
    prependTwistedRemainingHom schedule R b q
  by_cases hK : K.Connected
  · exact Or.inl hK
  · right
    have hexistsNotReachable :
        ∃ x : ↥(Rᶜ), ¬K.Reachable x anchor := by
      by_contra h
      push Not at h
      apply hK
      rw [K.connected_iff_exists_forall_reachable]
      exact ⟨anchor, fun x => (h x).symm⟩
    obtain ⟨x, hx⟩ := hexistsNotReachable
    have hcomponentHead :
        ∀ y : ↥(Rᶜ), K.Reachable x y → y.1 0 = !b := by
      intro y hxy
      have hyNotB : y.1 0 ≠ b := by
        intro hyb
        have hyAnchor : K.Reachable y anchor :=
          twisted_reachable_of_same_leading_bit
            schedule R b hhalfConnected y anchor
            hyb (by simp [anchor, prependTwistedRemainingHom])
        exact hx (hxy.trans hyAnchor)
      cases hy : y.1 0 <;> cases b <;> simp_all
    let A : Set ↥(Rᶜ) := reachableComponent K x
    have hAIntoRb :
        ∀ y : ↥A,
          scheduledTwistIntoHalf schedule m b
              (tailBits y.1.1) ∈ Rb := by
      intro y
      have hyReach : K.Reachable x y.1 := y.2
      have hyHead : y.1.1 0 = !b :=
        hcomponentHead y.1 hyReach
      change
        prependBit b
          (scheduledTwistIntoHalf schedule m b
            (tailBits y.1.1)) ∈ R
      by_contra hmateSurvives
      have hyRepr :
          prependBit (!b) (tailBits y.1.1) = y.1.1 := by
        rw [← hyHead]
        exact prependBit_head_tail y.1.1
      let mate : ↥(Rᶜ) :=
        ⟨prependBit b
            (scheduledTwistIntoHalf schedule m b
              (tailBits y.1.1)),
          Set.mem_compl hmateSurvives⟩
      have hyMate : K.Adj y.1 mate := by
        apply SimpleGraph.induce_adj.mpr
        rw [← hyRepr]
        exact
          twistedHypercube_adj_matching_into_half
            schedule m b (tailBits y.1.1)
      have hmateAnchor : K.Reachable mate anchor :=
        twisted_reachable_of_same_leading_bit
          schedule R b hhalfConnected mate anchor
          (by simp [mate])
          (by simp [anchor, prependTwistedRemainingHom])
      exact hx (hyReach.trans hyMate.reachable |>.trans hmateAnchor)
    let componentInjection : ↥A ↪ ↥Rb :=
      { toFun := fun y =>
          ⟨scheduledTwistIntoHalf schedule m b
              (tailBits y.1.1),
            hAIntoRb y⟩
        inj' := by
          intro y z hyz
          have htail :
              tailBits y.1.1 = tailBits z.1.1 := by
            apply (scheduledTwistIntoHalf schedule m b).injective
            exact congrArg Subtype.val hyz
          have hyHead : y.1.1 0 = !b :=
            hcomponentHead y.1 y.2
          have hzHead : z.1.1 0 = !b :=
            hcomponentHead z.1 z.2
          apply Subtype.ext
          apply Subtype.ext
          calc
            y.1.1 =
                prependBit (!b) (tailBits y.1.1) := by
              rw [← hyHead]
              exact (prependBit_head_tail y.1.1).symm
            _ = prependBit (!b) (tailBits z.1.1) := by
              rw [htail]
            _ = z.1.1 := by
              rw [← hzHead]
              exact prependBit_head_tail z.1.1 }
    have hAcard : A.ncard ≤ Rb.ncard := by
      rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
      exact
        Fintype.card_le_of_injective
          componentInjection componentInjection.injective
    have hAcardM : A.ncard ≤ m :=
      hAcard.trans (by simpa [Rb] using hhalfCard)
    have hAcardTwo : A.ncard ≤ 2 := by
      by_contra hnot
      have hthree : 3 ≤ A.ncard := by omega
      let Af : Finset ↥(Rᶜ) := (Set.toFinite A).toFinset
      have hAfCard : Af.card = A.ncard := by
        exact (Set.ncard_eq_toFinset_card A (Set.toFinite A)).symm
      have hAfThree : 3 ≤ Af.card := by omega
      have hAfConnected :
          (SimpleGraph.induce (Af : Set ↥(Rᶜ)) K).Connected := by
        have hAfSet : (Af : Set ↥(Rᶜ)) = A := by
          ext y
          simp [Af]
        rw [hAfSet]
        exact reachableComponent_connected K x
      obtain ⟨a, ha, c, hc, d, hd, hac, hcd, had⟩ :=
        exists_path_triple_of_connected_finset
          K
          (by
            intro u v w huv huw hvw
            exact
              (twistedHypercube_neighbors_not_adj
                schedule (m + 1) u.1 v.1 w.1
                (SimpleGraph.induce_adj.mp huv)
                (SimpleGraph.induce_adj.mp huw))
                (SimpleGraph.induce_adj.mp hvw))
          Af hAfConnected hAfThree
      have haA : a ∈ A := by simpa [Af] using ha
      have hcA : c ∈ A := by simpa [Af] using hc
      have hdA : d ∈ A := by simpa [Af] using hd
      have hacHost : host.Adj a.1 c.1 :=
        SimpleGraph.induce_adj.mp hac
      have hcdHost : host.Adj c.1 d.1 :=
        SimpleGraph.induce_adj.mp hcd
      have hadHost : a.1 ≠ d.1 := by
        intro h
        exact had (Subtype.ext h)
      let U : Finset (HypercubeVertex (m + 1)) :=
        ((closedNeighborhoodFinset host a.1) ∪
          (closedNeighborhoodFinset host c.1)) ∪
            (closedNeighborhoodFinset host d.1)
      have hULower : 3 * (m + 1) - 2 ≤ U.card := by
        exact
          three_mul_sub_two_le_closedNeighborhood_path_union
            host (m + 1)
            (twistedHypercube_degree schedule (m + 1))
            (twistedHypercube_neighbors_not_adj schedule (m + 1))
            (twistedHypercube_commonNeighbors_card_le_two
              schedule (m + 1))
            hacHost hcdHost hadHost
      let Aval : Set (HypercubeVertex (m + 1)) :=
        Subtype.val '' A
      have hclosedSubset :
          ∀ p : ↥(Rᶜ), p ∈ A →
            (closedNeighborhoodFinset host p.1 :
              Set (HypercubeVertex (m + 1))) ⊆ R ∪ Aval := by
        intro p hp z hz
        change z ∈ closedNeighborhoodFinset host p.1 at hz
        rw [mem_closedNeighborhoodFinset_iff] at hz
        by_cases hzR : z ∈ R
        · exact Or.inl hzR
        · apply Or.inr
          let z' : ↥(Rᶜ) := ⟨z, Set.mem_compl hzR⟩
          refine ⟨z', ?_, rfl⟩
          rcases hz with rfl | hpz
          · exact hp
          · exact hp.trans
              (SimpleGraph.induce_adj.mpr hpz).reachable
      have hUSubset :
          (U : Set (HypercubeVertex (m + 1))) ⊆ R ∪ Aval := by
        intro z hz
        simp only [U, Finset.mem_coe, Finset.mem_union] at hz
        rcases hz with (hz | hz) | hz
        · exact hclosedSubset a haA hz
        · exact hclosedSubset c hcA hz
        · exact hclosedSubset d hdA hz
      have hAvalCard : Aval.ncard = A.ncard := by
        exact
          Set.ncard_image_of_injective
            A Subtype.val_injective
      have hUUpper : U.card ≤ R.ncard + A.ncard := by
        calc
          U.card = (U : Set (HypercubeVertex (m + 1))).ncard := by
            simp
          _ ≤ (R ∪ Aval).ncard :=
            Set.ncard_le_ncard hUSubset (Set.toFinite (R ∪ Aval))
          _ ≤ R.ncard + Aval.ncard :=
            Set.ncard_union_le R Aval
          _ = R.ncard + A.ncard := by rw [hAvalCard]
      omega
    exact
      ⟨{
        anchor := x
        componentCard := by simpa [A] using hAcardTwo
      }⟩

/--
If both recursive halves are disconnected exactly at the critical deletion
count, their isolated anchors are the only possible vertices outside the two
connected cores.
-/
theorem twistedHypercube_connected_or_small_component_of_two_isolated_halves
    (schedule : TwistSchedule) {m : ℕ} (hm : 4 ≤ m)
    (R : Set (HypercubeVertex (m + 1)))
    (hfalseCard : (twistedHalfFaults R false).ncard = m)
    (htrueCard : (twistedHalfFaults R true).ncard = m)
    (x₀ : ↥((twistedHalfFaults R false)ᶜ))
    (hx₀isolated :
      ∀ y : ↥((twistedHalfFaults R false)ᶜ),
        ¬(SimpleGraph.induce (twistedHalfFaults R false)ᶜ
          (twistedHypercube schedule m)).Adj x₀ y)
    (x₁ : ↥((twistedHalfFaults R true)ᶜ))
    (hx₁isolated :
      ∀ y : ↥((twistedHalfFaults R true)ᶜ),
        ¬(SimpleGraph.induce (twistedHalfFaults R true)ᶜ
          (twistedHypercube schedule m)).Adj x₁ y) :
    (SimpleGraph.induce Rᶜ
      (twistedHypercube schedule (m + 1))).Connected ∨
      Nonempty
        (AtMostTwoComponentWitness
          (SimpleGraph.induce Rᶜ
            (twistedHypercube schedule (m + 1)))) := by
  classical
  let G := twistedHypercube schedule m
  let K :=
    SimpleGraph.induce Rᶜ
      (twistedHypercube schedule (m + 1))
  let R₀ := twistedHalfFaults R false
  let R₁ := twistedHalfFaults R true
  let cross := scheduledTwistEquiv schedule m
  have hR₀eq :
      R₀ = G.neighborSet x₀.1 := by
    exact
      twistedFaults_eq_neighborSet_of_isolated
        schedule R₀ (by simpa [R₀] using hfalseCard)
        x₀ (by simpa [R₀, G] using hx₀isolated)
  have hR₁eq :
      R₁ = G.neighborSet x₁.1 := by
    exact
      twistedFaults_eq_neighborSet_of_isolated
        schedule R₁ (by simpa [R₁] using htrueCard)
        x₁ (by simpa [R₁, G] using hx₁isolated)
  let D₀ : Set (HypercubeVertex m) :=
    closedNeighborhoodFinset G x₀.1
  let D₁ : Set (HypercubeVertex m) :=
    closedNeighborhoodFinset G x₁.1
  have hR₀subsetD₀ : R₀ ⊆ D₀ := by
    intro y hy
    change y ∈ closedNeighborhoodFinset G x₀.1
    rw [mem_closedNeighborhoodFinset_iff]
    exact Or.inr (by simpa [hR₀eq] using hy)
  have hR₁subsetD₁ : R₁ ⊆ D₁ := by
    intro y hy
    change y ∈ closedNeighborhoodFinset G x₁.1
    rw [mem_closedNeighborhoodFinset_iff]
    exact Or.inr (by simpa [hR₁eq] using hy)
  have hcore₀ :
      (SimpleGraph.induce D₀ᶜ G).Connected := by
    simpa [D₀, G] using
      twistedHypercube_connected_outside_closedNeighborhood
        schedule hm x₀.1
  have hcore₁ :
      (SimpleGraph.induce D₁ᶜ G).Connected := by
    simpa [D₁, G] using
      twistedHypercube_connected_outside_closedNeighborhood
        schedule hm x₁.1
  obtain ⟨z, hzD₀, hcrosszD₁⟩ :=
    exists_twisted_matching_outside_closedNeighborhoods
      schedule hm x₀.1 x₁.1
  have hzR₀ : z ∉ R₀ :=
    fun hz => hzD₀ (hR₀subsetD₀ hz)
  have hcrosszR₁ : cross z ∉ R₁ :=
    fun hz => hcrosszD₁ (hR₁subsetD₁ hz)
  let p₀ : ↥(Rᶜ) :=
    ⟨prependBit false z, by
      change z ∉ R₀
      exact hzR₀⟩
  let p₁ : ↥(Rᶜ) :=
    ⟨prependBit true (cross z), by
      change cross z ∉ R₁
      exact hcrosszR₁⟩
  have hp₀p₁ : K.Adj p₀ p₁ := by
    apply SimpleGraph.induce_adj.mpr
    apply
      (twistedHypercube_prependBit_adj_cross
        schedule m z (cross z)).mpr
    rfl
  let a₀ : ↥(Rᶜ) :=
    ⟨prependBit false x₀.1, x₀.2⟩
  let a₁ : ↥(Rᶜ) :=
    ⟨prependBit true x₁.1, x₁.2⟩
  by_cases hcross₀Fault : cross x₀.1 ∈ R₁
  · right
    exact
      ⟨AtMostTwoComponentWitness.ofIsolated a₀
        (by
          simpa [a₀, K, R₀, R₁, G, cross] using
            twisted_false_anchor_isolated
              schedule R x₀
              (by simpa [R₀, G] using hR₀eq)
              (by simpa [R₁, cross] using hcross₀Fault))⟩
  · by_cases hcross₁Fault : cross.symm x₁.1 ∈ R₀
    · right
      exact
        ⟨AtMostTwoComponentWitness.ofIsolated a₁
          (by
            simpa [a₁, K, R₀, R₁, G, cross] using
              twisted_true_anchor_isolated
                schedule R x₁
                (by simpa [R₁, G] using hR₁eq)
                (by simpa [R₀, cross] using hcross₁Fault))⟩
    · by_cases hanchors : cross x₀.1 = x₁.1
      · right
        have hinverse : cross.symm x₁.1 = x₀.1 := by
          rw [← hanchors]
          simp
        refine
          ⟨AtMostTwoComponentWitness.ofClosedPair a₀ a₁ ?_⟩
        intro u hu v huv
        simp only [
          Set.mem_insert_iff,
          Set.mem_singleton_iff,
        ] at hu ⊢
        rcases hu with rfl | rfl
        · right
          apply Subtype.ext
          have hv :=
            twisted_false_anchor_surviving_neighbor_eq
              schedule R x₀
              (by simpa [R₀, G] using hR₀eq)
              v (by simpa [a₀, K] using huv)
          simpa [a₁, cross, hanchors] using hv
        · left
          apply Subtype.ext
          have hv :=
            twisted_true_anchor_surviving_neighbor_eq
              schedule R x₁
              (by simpa [R₁, G] using hR₁eq)
              v (by simpa [a₁, K] using huv)
          simpa [a₀, cross, hinverse] using hv
      · left
        have reachLower :
            ∀ w : ↥(Rᶜ), w.1 0 = false →
              tailBits w.1 ≠ x₀.1 → K.Reachable w p₀ := by
          intro w hwHead hwNe
          have hwrepr :
              prependBit false (tailBits w.1) = w.1 := by
            rw [← hwHead]
            exact prependBit_head_tail w.1
          have hwD₀ : tailBits w.1 ∉ D₀ := by
            intro hwD
            change
              tailBits w.1 ∈
                closedNeighborhoodFinset G x₀.1 at hwD
            rw [mem_closedNeighborhoodFinset_iff] at hwD
            rcases hwD with hwEq | hwAdj
            · exact hwNe hwEq
            · have hwFault : tailBits w.1 ∈ R₀ := by
                rw [hR₀eq]
                exact hwAdj
              exact w.2 (by
                rw [← hwrepr]
                exact hwFault)
          have hreach :=
            twisted_reachable_inside_half_core
              schedule R false D₀
              (by simpa [R₀] using hR₀subsetD₀)
              (by simpa [G] using hcore₀)
              (tailBits w.1) z hwD₀ hzD₀
          have hwEq :
              (⟨prependBit false (tailBits w.1), by
                  change tailBits w.1 ∉ R₀
                  intro hwR
                  exact hwD₀ (hR₀subsetD₀ hwR)⟩ :
                ↥(Rᶜ)) = w :=
            Subtype.ext hwrepr
          simpa [K, p₀, hwEq] using hreach
        have reachUpper :
            ∀ w : ↥(Rᶜ), w.1 0 = true →
              tailBits w.1 ≠ x₁.1 → K.Reachable w p₁ := by
          intro w hwHead hwNe
          have hwrepr :
              prependBit true (tailBits w.1) = w.1 := by
            rw [← hwHead]
            exact prependBit_head_tail w.1
          have hwD₁ : tailBits w.1 ∉ D₁ := by
            intro hwD
            change
              tailBits w.1 ∈
                closedNeighborhoodFinset G x₁.1 at hwD
            rw [mem_closedNeighborhoodFinset_iff] at hwD
            rcases hwD with hwEq | hwAdj
            · exact hwNe hwEq
            · have hwFault : tailBits w.1 ∈ R₁ := by
                rw [hR₁eq]
                exact hwAdj
              exact w.2 (by
                rw [← hwrepr]
                exact hwFault)
          have hreach :=
            twisted_reachable_inside_half_core
              schedule R true D₁
              (by simpa [R₁] using hR₁subsetD₁)
              (by simpa [G] using hcore₁)
              (tailBits w.1) (cross z) hwD₁ hcrosszD₁
          have hwEq :
              (⟨prependBit true (tailBits w.1), by
                  change tailBits w.1 ∉ R₁
                  intro hwR
                  exact hwD₁ (hR₁subsetD₁ hwR)⟩ :
                ↥(Rᶜ)) = w :=
            Subtype.ext hwrepr
          simpa [K, p₁, hwEq] using hreach
        have reachAnchor : ∀ w : ↥(Rᶜ), K.Reachable w p₀ := by
          intro w
          cases hwHead : w.1 0
          · by_cases hwAnchor : tailBits w.1 = x₀.1
            · have hwEq : w = a₀ := by
                apply Subtype.ext
                calc
                  w.1 =
                      prependBit false (tailBits w.1) := by
                    rw [← hwHead]
                    exact (prependBit_head_tail w.1).symm
                  _ = prependBit false x₀.1 := by rw [hwAnchor]
                  _ = a₀.1 := rfl
              subst w
              let mate : ↥(Rᶜ) :=
                ⟨prependBit true (cross x₀.1), by
                  change cross x₀.1 ∉ R₁
                  exact hcross₀Fault⟩
              have ha₀mate : K.Adj a₀ mate := by
                apply SimpleGraph.induce_adj.mpr
                exact
                  (twistedHypercube_prependBit_adj_cross
                    schedule m x₀.1 (cross x₀.1)).mpr rfl
              exact
                ha₀mate.reachable.trans
                  ((reachUpper mate (by simp [mate])
                    (by simpa [mate, cross] using hanchors)).trans
                    hp₀p₁.reachable.symm)
            · exact reachLower w hwHead hwAnchor
          · by_cases hwAnchor : tailBits w.1 = x₁.1
            · have hwEq : w = a₁ := by
                apply Subtype.ext
                calc
                  w.1 =
                      prependBit true (tailBits w.1) := by
                    rw [← hwHead]
                    exact (prependBit_head_tail w.1).symm
                  _ = prependBit true x₁.1 := by rw [hwAnchor]
                  _ = a₁.1 := rfl
              subst w
              let mate : ↥(Rᶜ) :=
                ⟨prependBit false (cross.symm x₁.1), by
                  change cross.symm x₁.1 ∉ R₀
                  exact hcross₁Fault⟩
              have ha₁mate : K.Adj a₁ mate := by
                apply SimpleGraph.induce_adj.mpr
                rw [SimpleGraph.adj_comm]
                apply
                  (twistedHypercube_prependBit_adj_cross
                    schedule m (cross.symm x₁.1) x₁.1).mpr
                simp [cross]
              have hmateNe :
                  cross.symm x₁.1 ≠ x₀.1 := by
                intro h
                apply hanchors
                rw [← h]
                simp [cross]
              exact
                ha₁mate.reachable.trans
                  (reachLower mate (by simp [mate]) hmateNe)
            · exact
                (reachUpper w hwHead hwAnchor).trans
                  hp₀p₁.reachable.symm
        letI : Nonempty ↥(Rᶜ) := ⟨p₀⟩
        refine ⟨?_⟩
        intro u v
        exact (reachAnchor u).trans (reachAnchor v).symm

/--
At the exact one-extra-connectivity threshold, every disconnected scheduled
twisted cube has a component containing at most two surviving vertices.
-/
theorem twistedHypercube_connected_or_small_component_at_critical
    (schedule : TwistSchedule) {m : ℕ} (hm : 4 ≤ m)
    (R : Set (HypercubeVertex (m + 1)))
    (hR : R.ncard ≤ 2 * m) :
    (SimpleGraph.induce Rᶜ
      (twistedHypercube schedule (m + 1))).Connected ∨
      Nonempty
        (AtMostTwoComponentWitness
          (SimpleGraph.induce Rᶜ
            (twistedHypercube schedule (m + 1)))) := by
  let R₀ := twistedHalfFaults R false
  let R₁ := twistedHalfFaults R true
  have hsum : R₀.ncard + R₁.ncard = R.ncard := by
    simpa [R₀, R₁] using ncard_twistedHalfFaults_add R
  by_cases hfalse : R₀.ncard < m
  · have hconnected :
        (SimpleGraph.induce R₀ᶜ
          (twistedHypercube schedule m)).Connected :=
      twistedHypercube_connected_after_small_deletion
        schedule m R₀ hfalse
    exact
      twistedHypercube_connected_or_small_component_of_connected_half
        schedule R false
        (by simpa [R₀] using hconnected)
        (by simpa [R₀] using (Nat.le_of_lt hfalse))
        hR
  · by_cases htrue : R₁.ncard < m
    · have hconnected :
          (SimpleGraph.induce R₁ᶜ
            (twistedHypercube schedule m)).Connected :=
        twistedHypercube_connected_after_small_deletion
          schedule m R₁ htrue
      exact
        twistedHypercube_connected_or_small_component_of_connected_half
          schedule R true
          (by simpa [R₁] using hconnected)
          (by simpa [R₁] using (Nat.le_of_lt htrue))
          hR
    · have hfalseCard : R₀.ncard = m := by omega
      have htrueCard : R₁.ncard = m := by omega
      have hsmall : m < 2 * m - 2 := by omega
      rcases
          twistedHypercube_connected_or_exists_isolated_after_few_deletions
            schedule (by omega) R₀
              (by simpa [hfalseCard] using hsmall) with
        hconnected₀ | ⟨x₀, hx₀isolated⟩
      · exact
          twistedHypercube_connected_or_small_component_of_connected_half
            schedule R false
            (by simpa [R₀] using hconnected₀)
            (by simpa [R₀, hfalseCard])
            hR
      · rcases
            twistedHypercube_connected_or_exists_isolated_after_few_deletions
              schedule (by omega) R₁
                (by simpa [htrueCard] using hsmall) with
          hconnected₁ | ⟨x₁, hx₁isolated⟩
        · exact
            twistedHypercube_connected_or_small_component_of_connected_half
              schedule R true
              (by simpa [R₁] using hconnected₁)
              (by simpa [R₁, htrueCard])
              hR
        · exact
            twistedHypercube_connected_or_small_component_of_two_isolated_halves
              schedule hm R
              (by simpa [R₀] using hfalseCard)
              (by simpa [R₁] using htrueCard)
              (by simpa [R₀] using x₀)
              (by simpa [R₀] using hx₀isolated)
              (by simpa [R₁] using x₁)
              (by simpa [R₁] using hx₁isolated)

end TopoProof
