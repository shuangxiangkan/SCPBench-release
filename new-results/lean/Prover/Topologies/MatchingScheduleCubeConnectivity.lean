import Prover.Certificates.NeighborhoodBoundary
import Prover.Topologies.MatchingScheduleCube
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card.Arithmetic

open Set
open scoped SimpleGraph

namespace TopoProof

/-- Faults in one leading-bit half of a scheduled matchingScheduled hypercube. -/
def matchingScheduledHalfFaults {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) (b : Bool) :
    Set (HypercubeVertex n) :=
  {x | prependBit b x ∈ R}

/-- The corresponding slice of the original high-dimensional fault set. -/
def matchingScheduledFaultSlice {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) (b : Bool) :
    Set (HypercubeVertex (n + 1)) :=
  {x | x ∈ R ∧ x 0 = b}

theorem image_matchingScheduledHalfFaults {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) (b : Bool) :
    prependBit b '' matchingScheduledHalfFaults R b =
      matchingScheduledFaultSlice R b := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, by simp⟩
  · rintro ⟨hvR, hvb⟩
    refine ⟨tailBits v, ?_, ?_⟩
    · change prependBit b (tailBits v) ∈ R
      rw [← hvb]
      simpa using hvR
    · rw [← hvb]
      exact prependBit_head_tail v

theorem ncard_matchingScheduledFaultSlice {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) (b : Bool) :
    (matchingScheduledFaultSlice R b).ncard =
      (matchingScheduledHalfFaults R b).ncard := by
  rw [← image_matchingScheduledHalfFaults R b]
  exact Set.ncard_image_of_injective _
    (prependBit_injective b)

theorem matchingScheduledFaultSlice_false_union_true {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) :
    matchingScheduledFaultSlice R false ∪
      matchingScheduledFaultSlice R true = R := by
  ext v
  constructor
  · rintro (⟨hv, -⟩ | ⟨hv, -⟩)
    · exact hv
    · exact hv
  · intro hv
    cases h : v 0
    · exact Or.inl ⟨hv, h⟩
    · exact Or.inr ⟨hv, h⟩

theorem matchingScheduledFaultSlice_false_disjoint_true {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) :
    Disjoint (matchingScheduledFaultSlice R false)
      (matchingScheduledFaultSlice R true) := by
  rw [Set.disjoint_left]
  intro v hvf hvt
  exact Bool.false_ne_true (hvf.2.symm.trans hvt.2)

/-- The two lower-dimensional fault counts add up to the full count. -/
theorem ncard_matchingScheduledHalfFaults_add {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) :
    (matchingScheduledHalfFaults R false).ncard +
        (matchingScheduledHalfFaults R true).ncard =
      R.ncard := by
  rw [
    ← ncard_matchingScheduledFaultSlice R false,
    ← ncard_matchingScheduledFaultSlice R true,
    ← Set.ncard_union_eq
      (matchingScheduledFaultSlice_false_disjoint_true R),
    matchingScheduledFaultSlice_false_union_true,
  ]

/-- Embed one surviving half into the surviving high-dimensional graph. -/
def prependMatchingRemainingHom
    (schedule : MatchingSchedule) {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) (b : Bool) :
    SimpleGraph.induce (matchingScheduledHalfFaults R b)ᶜ
        (matchingScheduleCube schedule n) →g
      SimpleGraph.induce Rᶜ (matchingScheduleCube schedule (n + 1)) where
  toFun x :=
    ⟨prependBit b x.1, by
      change prependBit b x.1 ∉ R
      exact x.2⟩
  map_rel' := by
    intro x y hxy
    apply SimpleGraph.induce_adj.mpr
    apply
      (matchingScheduleCube_prependBit_adj_same
        schedule n b x.1 y.1).mpr
    exact SimpleGraph.induce_adj.mp hxy

/-- Paths inside one surviving half remain paths in the full graph. -/
theorem matchingScheduled_reachable_of_same_leading_bit
    (schedule : MatchingSchedule) {n : ℕ}
    (R : Set (HypercubeVertex (n + 1))) (b : Bool)
    (hconnected :
      (SimpleGraph.induce (matchingScheduledHalfFaults R b)ᶜ
        (matchingScheduleCube schedule n)).Connected)
    (u v : ↥(Rᶜ)) (hu : u.1 0 = b) (hv : v.1 0 = b) :
    (SimpleGraph.induce Rᶜ
      (matchingScheduleCube schedule (n + 1))).Reachable u v := by
  let u' : ↥((matchingScheduledHalfFaults R b)ᶜ) :=
    ⟨tailBits u.1, by
      change prependBit b (tailBits u.1) ∉ R
      have hrepr :
          prependBit b (tailBits u.1) = u.1 := by
        rw [← hu]
        exact prependBit_head_tail u.1
      rw [hrepr]
      exact (Set.mem_compl_iff R u.1).mp u.2⟩
  let v' : ↥((matchingScheduledHalfFaults R b)ᶜ) :=
    ⟨tailBits v.1, by
      change prependBit b (tailBits v.1) ∉ R
      have hrepr :
          prependBit b (tailBits v.1) = v.1 := by
        rw [← hv]
        exact prependBit_head_tail v.1
      rw [hrepr]
      exact (Set.mem_compl_iff R v.1).mp v.2⟩
  have hreach :=
    (hconnected u' v').map (prependMatchingRemainingHom schedule R b)
  have hu' : prependMatchingRemainingHom schedule R b u' = u := by
    apply Subtype.ext
    dsimp [prependMatchingRemainingHom, u']
    rw [← hu]
    exact prependBit_head_tail u.1
  have hv' : prependMatchingRemainingHom schedule R b v' = v := by
    apply Subtype.ext
    dsimp [prependMatchingRemainingHom, v']
    rw [← hv]
    exact prependBit_head_tail v.1
  simpa [hu', hv'] using hreach

/--
Tail-coordinate equivalence that maps a vertex in half `!b` to its unique
matching neighbor in half `b`.
-/
def matchingScheduleIntoHalf
    (schedule : MatchingSchedule) (n : ℕ) (b : Bool) :
    HypercubeVertex n ≃ HypercubeVertex n :=
  if b then
    matchingScheduleEquiv schedule n
  else
    (matchingScheduleEquiv schedule n).symm

@[simp]
theorem matchingScheduleIntoHalf_false
    (schedule : MatchingSchedule) (n : ℕ) (x : HypercubeVertex n) :
    matchingScheduleIntoHalf schedule n false x =
      (matchingScheduleEquiv schedule n).symm x := by
  simp [matchingScheduleIntoHalf]

@[simp]
theorem matchingScheduleIntoHalf_true
    (schedule : MatchingSchedule) (n : ℕ) (x : HypercubeVertex n) :
    matchingScheduleIntoHalf schedule n true x =
      matchingScheduleEquiv schedule n x := by
  simp [matchingScheduleIntoHalf]

/-- A vertex in half `!b` is adjacent to its matching vertex in half `b`. -/
theorem matchingScheduleCube_adj_matching_into_half
    (schedule : MatchingSchedule) (n : ℕ) (b : Bool)
    (x : HypercubeVertex n) :
    (matchingScheduleCube schedule (n + 1)).Adj
      (prependBit (!b) x)
      (prependBit b (matchingScheduleIntoHalf schedule n b x)) := by
  cases b
  · rw [SimpleGraph.adj_comm]
    apply
      (matchingScheduleCube_prependBit_adj_cross
        schedule n _ _).mpr
    simp
  · apply
      (matchingScheduleCube_prependBit_adj_cross
        schedule n _ _).mpr
    simp

/-- Distinct one-bit vectors are adjacent in the ordinary one-cube. -/
theorem hypercube_one_adj_of_ne_for_matchingScheduled
    {x y : HypercubeVertex 1} (hxy : x ≠ y) :
    (hypercube 1).Adj x y := by
  rw [hypercube_adj]
  have hcoord : x 0 ≠ y 0 := by
    intro h
    apply hxy
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact h
  have hdiff : differingCoordinates x y = Finset.univ := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [differingCoordinates, hcoord]
  rw [hdiff]
  simp

/-- The two vertices of every scheduled one-dimensional cube are adjacent. -/
theorem matchingScheduleCube_one_adj_of_ne
    (schedule : MatchingSchedule)
    {x y : HypercubeVertex 1} (hxy : x ≠ y) :
    (matchingScheduleCube schedule 1).Adj x y := by
  by_cases hx : x = zeroVertex 1
  · subst x
    apply
      (matchingScheduleCube_zero_adj_iff_hypercube_zero_adj
        schedule 1 y).mpr
    exact hypercube_one_adj_of_ne_for_matchingScheduled hxy
  · by_cases hy : y = zeroVertex 1
    · subst y
      rw [SimpleGraph.adj_comm]
      apply
        (matchingScheduleCube_zero_adj_iff_hypercube_zero_adj
          schedule 1 x).mpr
      exact hypercube_one_adj_of_ne_for_matchingScheduled hxy.symm
    · exfalso
      apply hxy
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      have hxtrue : x 0 = true := by
        cases h : x 0
        · have hzero : x = zeroVertex 1 := by
            funext j
            have hj : j = 0 := Fin.eq_zero j
            subst j
            simpa [zeroVertex] using h
          exact (hx hzero).elim
        · rfl
      have hytrue : y 0 = true := by
        cases h : y 0
        · have hzero : y = zeroVertex 1 := by
            funext j
            have hj : j = 0 := Fin.eq_zero j
            subst j
            simpa [zeroVertex] using h
          exact (hy hzero).elim
        · rfl
      rw [hxtrue, hytrue]

/--
Deleting fewer than `n` vertices leaves every scheduled `n`-dimensional
matchingScheduled hypercube connected.
-/
theorem matchingScheduleCube_connected_after_small_deletion
    (schedule : MatchingSchedule) :
    ∀ (n : ℕ) (R : Set (HypercubeVertex n)),
      R.ncard < n →
      (SimpleGraph.induce Rᶜ
        (matchingScheduleCube schedule n)).Connected := by
  intro n
  induction n with
  | zero =>
      intro R hR
      omega
  | succ m ih =>
      intro R hR
      by_cases hm : m = 0
      · subst m
        have hRzero : R.ncard = 0 := by omega
        have hRempty : R = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite R)).mp hRzero
        let u₀ : ↥(Rᶜ) :=
          ⟨zeroVertex 1, by simp [hRempty]⟩
        letI : Nonempty ↥(Rᶜ) := ⟨u₀⟩
        refine ⟨?_⟩
        intro u v
        by_cases huv : u = v
        · subst v
          exact SimpleGraph.Reachable.rfl
        · apply SimpleGraph.Adj.reachable
          apply SimpleGraph.induce_adj.mpr
          apply matchingScheduleCube_one_adj_of_ne schedule
          intro huv'
          apply huv
          exact Subtype.ext huv'
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        let R₀ := matchingScheduledHalfFaults R false
        let R₁ := matchingScheduledHalfFaults R true
        let cross := matchingScheduleEquiv schedule m
        let matchedR₁ : Set (HypercubeVertex m) := cross.symm '' R₁
        have hsum : R₀.ncard + R₁.ncard = R.ncard := by
          exact ncard_matchingScheduledHalfFaults_add R
        have hmatched : matchedR₁.ncard = R₁.ncard := by
          exact Set.ncard_image_of_injective _ cross.symm.injective
        have hblocked_card :
            (R₀ ∪ matchedR₁).ncard <
              Nat.card (HypercubeVertex m) := by
          calc
            (R₀ ∪ matchedR₁).ncard ≤
                R₀.ncard + matchedR₁.ncard :=
              Set.ncard_union_le _ _
            _ = R.ncard := by rw [hmatched, hsum]
            _ ≤ m := by omega
            _ < 2 ^ m := Nat.lt_two_pow_self
            _ = Nat.card (HypercubeVertex m) := by
              rw [Nat.card_eq_fintype_card, card_hypercubeVertex]
        have hblocked_ne_univ : R₀ ∪ matchedR₁ ≠ Set.univ := by
          intro h
          rw [h, Set.ncard_univ] at hblocked_card
          exact Nat.lt_irrefl _ hblocked_card
        obtain ⟨z, hz⟩ :=
          Set.nonempty_compl.mpr hblocked_ne_univ
        have hznot : z ∉ R₀ ∪ matchedR₁ :=
          (Set.mem_compl_iff (R₀ ∪ matchedR₁) z).mp hz
        have hz₀ : z ∉ R₀ := fun hz₀ => hznot (Or.inl hz₀)
        have hzMatched : z ∉ matchedR₁ :=
          fun hz₁ => hznot (Or.inr hz₁)
        have hz₁ : cross z ∉ R₁ := by
          intro hbad
          apply hzMatched
          exact ⟨cross z, hbad, by simp [cross]⟩
        have hp₀R : prependBit false z ∉ R := hz₀
        have hp₁R : prependBit true (cross z) ∉ R := hz₁
        let p₀ : ↥(Rᶜ) :=
          ⟨prependBit false z, Set.mem_compl hp₀R⟩
        let p₁ : ↥(Rᶜ) :=
          ⟨prependBit true (cross z), Set.mem_compl hp₁R⟩
        have hp₀p₁ :
            (SimpleGraph.induce Rᶜ
              (matchingScheduleCube schedule (m + 1))).Adj p₀ p₁ := by
          apply SimpleGraph.induce_adj.mpr
          apply
            (matchingScheduleCube_prependBit_adj_cross
              schedule m _ _).mpr
          rfl
        letI : Nonempty ↥(Rᶜ) := ⟨p₀⟩
        by_cases hR₀zero : R₀.ncard = 0
        · have hR₀empty : R₀ = ∅ :=
            (Set.ncard_eq_zero (Set.toFinite R₀)).mp hR₀zero
          have hconn₀ :
              (SimpleGraph.induce R₀ᶜ
                (matchingScheduleCube schedule m)).Connected := by
            apply ih R₀
            omega
          refine ⟨?_⟩
          intro u v
          have reach_anchor :
              ∀ w : ↥(Rᶜ),
                (SimpleGraph.induce Rᶜ
                  (matchingScheduleCube schedule (m + 1))).Reachable
                    w p₀ := by
            intro w
            cases hw : w.1 0
            · exact matchingScheduled_reachable_of_same_leading_bit
                schedule R false hconn₀ w p₀ hw (by simp [p₀])
            · have hmateR :
                  prependBit false
                    (cross.symm (tailBits w.1)) ∉ R := by
                intro hbad
                have : cross.symm (tailBits w.1) ∈ R₀ := hbad
                rw [hR₀empty] at this
                exact this
              let mate : ↥(Rᶜ) :=
                ⟨prependBit false (cross.symm (tailBits w.1)),
                  Set.mem_compl hmateR⟩
              have hrepr :
                  prependBit true (tailBits w.1) = w.1 := by
                rw [← hw]
                exact prependBit_head_tail w.1
              have hwmate :
                  (SimpleGraph.induce Rᶜ
                    (matchingScheduleCube schedule (m + 1))).Adj w mate := by
                apply SimpleGraph.induce_adj.mpr
                rw [← hrepr]
                simpa [cross] using
                  matchingScheduleCube_adj_matching_into_half
                    schedule m false (tailBits w.1)
              exact hwmate.reachable.trans
                (matchingScheduled_reachable_of_same_leading_bit
                  schedule R false hconn₀ mate p₀
                  (by simp [mate]) (by simp [p₀]))
          exact (reach_anchor u).trans (reach_anchor v).symm
        · by_cases hR₁zero : R₁.ncard = 0
          · have hR₁empty : R₁ = ∅ :=
              (Set.ncard_eq_zero (Set.toFinite R₁)).mp hR₁zero
            have hconn₁ :
                (SimpleGraph.induce R₁ᶜ
                  (matchingScheduleCube schedule m)).Connected := by
              apply ih R₁
              omega
            refine ⟨?_⟩
            intro u v
            have reach_anchor :
                ∀ w : ↥(Rᶜ),
                  (SimpleGraph.induce Rᶜ
                    (matchingScheduleCube schedule (m + 1))).Reachable
                      w p₁ := by
              intro w
              cases hw : w.1 0
              · have hmateR :
                    prependBit true (cross (tailBits w.1)) ∉ R := by
                  intro hbad
                  have : cross (tailBits w.1) ∈ R₁ := hbad
                  rw [hR₁empty] at this
                  exact this
                let mate : ↥(Rᶜ) :=
                  ⟨prependBit true (cross (tailBits w.1)),
                    Set.mem_compl hmateR⟩
                have hrepr :
                    prependBit false (tailBits w.1) = w.1 := by
                  rw [← hw]
                  exact prependBit_head_tail w.1
                have hwmate :
                    (SimpleGraph.induce Rᶜ
                      (matchingScheduleCube schedule (m + 1))).Adj w mate := by
                  apply SimpleGraph.induce_adj.mpr
                  rw [← hrepr]
                  simp [mate, cross]
                exact hwmate.reachable.trans
                  (matchingScheduled_reachable_of_same_leading_bit
                    schedule R true hconn₁ mate p₁
                    (by simp [mate]) (by simp [p₁]))
              · exact matchingScheduled_reachable_of_same_leading_bit
                  schedule R true hconn₁ w p₁ hw (by simp [p₁])
            exact (reach_anchor u).trans (reach_anchor v).symm
          · have hR₀pos : 0 < R₀.ncard :=
              Nat.pos_of_ne_zero hR₀zero
            have hR₁pos : 0 < R₁.ncard :=
              Nat.pos_of_ne_zero hR₁zero
            have hconn₀ :
                (SimpleGraph.induce R₀ᶜ
                  (matchingScheduleCube schedule m)).Connected := by
              apply ih R₀
              omega
            have hconn₁ :
                (SimpleGraph.induce R₁ᶜ
                  (matchingScheduleCube schedule m)).Connected := by
              apply ih R₁
              omega
            refine ⟨?_⟩
            intro u v
            have reach_anchor :
                ∀ w : ↥(Rᶜ),
                  (SimpleGraph.induce Rᶜ
                    (matchingScheduleCube schedule (m + 1))).Reachable
                      w p₀ := by
              intro w
              cases hw : w.1 0
              · exact matchingScheduled_reachable_of_same_leading_bit
                  schedule R false hconn₀ w p₀ hw (by simp [p₀])
              · exact
                  (matchingScheduled_reachable_of_same_leading_bit
                    schedule R true hconn₁ w p₁ hw
                    (by simp [p₁])).trans
                    hp₀p₁.reachable.symm
            exact (reach_anchor u).trans (reach_anchor v).symm

/--
The generic closed-neighborhood estimate specialized to a scheduled matchingScheduled
hypercube.
-/
theorem two_mul_le_matchingScheduledVertexBoundary_add_card
    (schedule : MatchingSchedule) {m : ℕ}
    (C : Finset (HypercubeVertex m))
    (hlower : 2 ≤ C.card) (hupper : C.card ≤ m - 1) :
    2 * m ≤
      (vertexBoundaryFinset (matchingScheduleCube schedule m) C).card +
        C.card := by
  exact
    two_mul_le_vertexBoundaryFinset_add_card
      (matchingScheduleCube schedule m)
      m
      (matchingScheduleCube_degree schedule m)
      (matchingScheduleCube_neighbors_not_adj schedule m)
      (matchingScheduleCube_commonNeighbors_card_le_two schedule m)
      C hlower hupper

/--
If one half has fewer than `m` faults and the total has fewer than `2m`,
the surviving `(m + 1)`-dimensional matchingScheduled cube is connected or has an
isolated vertex.
-/
theorem matchingScheduleCube_connected_or_exists_isolated_of_half_small
    (schedule : MatchingSchedule) {m : ℕ}
    (R : Set (HypercubeVertex (m + 1))) (b : Bool)
    (hhalf : (matchingScheduledHalfFaults R b).ncard < m)
    (hR : R.ncard < 2 * m) :
    (SimpleGraph.induce Rᶜ
      (matchingScheduleCube schedule (m + 1))).Connected ∨
      ∃ x : ↥(Rᶜ), ∀ y : ↥(Rᶜ),
        ¬(SimpleGraph.induce Rᶜ
          (matchingScheduleCube schedule (m + 1))).Adj x y := by
  classical
  let Rb := matchingScheduledHalfFaults R b
  let Rother := matchingScheduledHalfFaults R (!b)
  let host := matchingScheduleCube schedule (m + 1)
  let G := SimpleGraph.induce Rᶜ host
  have hhalf_connected :
      (SimpleGraph.induce Rbᶜ
        (matchingScheduleCube schedule m)).Connected := by
    apply matchingScheduleCube_connected_after_small_deletion schedule m Rb
    exact hhalf
  let q : ↥(Rbᶜ) := Classical.choice hhalf_connected.nonempty
  let anchor : ↥(Rᶜ) :=
    prependMatchingRemainingHom schedule R b q
  by_cases hG : G.Connected
  · exact Or.inl hG
  · right
    have hexists_not_reachable :
        ∃ x : ↥(Rᶜ), ¬G.Reachable x anchor := by
      by_contra h
      push Not at h
      apply hG
      rw [G.connected_iff_exists_forall_reachable]
      exact ⟨anchor, fun x => (h x).symm⟩
    obtain ⟨x, hx⟩ := hexists_not_reachable
    have hx_head_ne : x.1 0 ≠ b := by
      intro hxb
      apply hx
      exact matchingScheduled_reachable_of_same_leading_bit
        schedule R b hhalf_connected x anchor
        hxb (by simp [anchor, prependMatchingRemainingHom])
    have hx_head : x.1 0 = !b := by
      cases hxb : x.1 0 <;> cases b <;> simp_all
    let C : Finset (HypercubeVertex m) :=
      Finset.univ.filter fun t =>
        ∃ ht : prependBit (!b) t ∉ R,
          G.Reachable x
            ⟨prependBit (!b) t, Set.mem_compl ht⟩
    have mem_C_iff (t : HypercubeVertex m) :
        t ∈ C ↔
          ∃ ht : prependBit (!b) t ∉ R,
            G.Reachable x
              ⟨prependBit (!b) t, Set.mem_compl ht⟩ := by
      simp [C]
    have hx_repr :
        prependBit (!b) (tailBits x.1) = x.1 := by
      rw [← hx_head]
      exact prependBit_head_tail x.1
    have hx_tail_survives :
        prependBit (!b) (tailBits x.1) ∉ R := by
      rw [hx_repr]
      exact (Set.mem_compl_iff R x.1).mp x.2
    have hx_tail_mem : tailBits x.1 ∈ C := by
      rw [mem_C_iff]
      refine ⟨hx_tail_survives, ?_⟩
      have heq :
          (⟨prependBit (!b) (tailBits x.1),
              Set.mem_compl hx_tail_survives⟩ : ↥(Rᶜ)) = x :=
        Subtype.ext hx_repr
      rw [heq]
    have C_maps_into_Rb :
        ∀ t ∈ C,
          matchingScheduleIntoHalf schedule m b t ∈ Rb := by
      intro t htC
      obtain ⟨ht_survives, ht_reachable⟩ :=
        (mem_C_iff t).mp htC
      change
        prependBit b (matchingScheduleIntoHalf schedule m b t) ∈ R
      by_contra hmate_survives
      let vt : ↥(Rᶜ) :=
        ⟨prependBit (!b) t, Set.mem_compl ht_survives⟩
      let mate : ↥(Rᶜ) :=
        ⟨prependBit b (matchingScheduleIntoHalf schedule m b t),
          Set.mem_compl hmate_survives⟩
      have hvt_mate : G.Adj vt mate := by
        apply SimpleGraph.induce_adj.mpr
        exact matchingScheduleCube_adj_matching_into_half schedule m b t
      have hmate_anchor : G.Reachable mate anchor :=
        matchingScheduled_reachable_of_same_leading_bit
          schedule R b hhalf_connected mate anchor
          (by simp [mate]) (by simp [anchor, prependMatchingRemainingHom])
      exact hx (ht_reachable.trans hvt_mate.reachable |>.trans hmate_anchor)
    have hC_card : C.card ≤ Rb.ncard := by
      let f : ↥C ↪ ↥Rb :=
        { toFun := fun t =>
            ⟨matchingScheduleIntoHalf schedule m b t.1,
              C_maps_into_Rb t.1 t.2⟩
          inj' := by
            intro t u htu
            apply Subtype.ext
            apply (matchingScheduleIntoHalf schedule m b).injective
            exact congrArg Subtype.val htu }
      simpa only [
        Fintype.card_coe,
        Set.fintypeCard_eq_ncard,
      ] using Fintype.card_le_of_injective f f.injective
    have boundary_subset_other_faults :
        (vertexBoundaryFinset
          (matchingScheduleCube schedule m) C :
            Set (HypercubeVertex m)) ⊆ Rother := by
      intro y hy_boundary
      have hy_union :
          y ∈ C.biUnion
            (closedNeighborhoodFinset
              (matchingScheduleCube schedule m)) :=
        (Finset.mem_sdiff.mp hy_boundary).1
      have hy_not_C : y ∉ C :=
        (Finset.mem_sdiff.mp hy_boundary).2
      obtain ⟨t, htC, hty⟩ :=
        Finset.mem_biUnion.mp hy_union
      rw [mem_closedNeighborhoodFinset_iff] at hty
      rcases hty with rfl | hty
      · exact False.elim (hy_not_C htC)
      · obtain ⟨ht_survives, ht_reachable⟩ :=
          (mem_C_iff t).mp htC
        change prependBit (!b) y ∈ R
        by_contra hy_survives
        let vt : ↥(Rᶜ) :=
          ⟨prependBit (!b) t, Set.mem_compl ht_survives⟩
        let vy : ↥(Rᶜ) :=
          ⟨prependBit (!b) y, Set.mem_compl hy_survives⟩
        have hvt_vy : G.Adj vt vy := by
          apply SimpleGraph.induce_adj.mpr
          exact
            (matchingScheduleCube_prependBit_adj_same
              schedule m (!b) t y).mpr hty
        apply hy_not_C
        rw [mem_C_iff]
        exact ⟨hy_survives, ht_reachable.trans hvt_vy.reachable⟩
    have hboundary_card :
        (vertexBoundaryFinset
          (matchingScheduleCube schedule m) C).card ≤
          Rother.ncard := by
      rw [Set.ncard_eq_toFinset_card Rother (Set.toFinite Rother)]
      apply Finset.card_le_card
      intro y hy
      exact (Set.toFinite Rother).mem_toFinset.mpr
        (boundary_subset_other_faults hy)
    have hhalf_sum : Rother.ncard + Rb.ncard = R.ncard := by
      cases b
      · simpa [Rb, Rother, Nat.add_comm] using
          ncard_matchingScheduledHalfFaults_add R
      · simpa [Rb, Rother] using ncard_matchingScheduledHalfFaults_add R
    have hboundary_add_C :
        (vertexBoundaryFinset
          (matchingScheduleCube schedule m) C).card + C.card ≤
          R.ncard := by
      calc
        (vertexBoundaryFinset
            (matchingScheduleCube schedule m) C).card + C.card ≤
            Rother.ncard + Rb.ncard :=
          Nat.add_le_add hboundary_card hC_card
        _ = R.ncard := hhalf_sum
    have hC_nonempty : C.Nonempty :=
      ⟨tailBits x.1, hx_tail_mem⟩
    have hC_card_one : C.card = 1 := by
      by_contra hcard
      have htwo : 2 ≤ C.card := by
        have hpos : 0 < C.card := Finset.card_pos.mpr hC_nonempty
        omega
      have hhalf' : Rb.ncard < m := by
        simpa [Rb] using hhalf
      have hupper : C.card ≤ m - 1 := by omega
      have hlower :=
        two_mul_le_matchingScheduledVertexBoundary_add_card
          schedule C htwo hupper
      omega
    refine ⟨x, ?_⟩
    intro y hxy
    by_cases hyb : y.1 0 = b
    · have hy_anchor : G.Reachable y anchor :=
        matchingScheduled_reachable_of_same_leading_bit
          schedule R b hhalf_connected y anchor
          hyb (by simp [anchor, prependMatchingRemainingHom])
      exact hx (hxy.reachable.trans hy_anchor)
    · have hy_head : y.1 0 = !b := by
        cases hy : y.1 0 <;> cases b <;> simp_all
      have hy_repr :
          prependBit (!b) (tailBits y.1) = y.1 := by
        rw [← hy_head]
        exact prependBit_head_tail y.1
      have hy_tail_survives :
          prependBit (!b) (tailBits y.1) ∉ R := by
        rw [hy_repr]
        exact (Set.mem_compl_iff R y.1).mp y.2
      have hy_tail_mem : tailBits y.1 ∈ C := by
        rw [mem_C_iff]
        refine ⟨hy_tail_survives, ?_⟩
        have heq :
            (⟨prependBit (!b) (tailBits y.1),
                Set.mem_compl hy_tail_survives⟩ : ↥(Rᶜ)) = y :=
          Subtype.ext hy_repr
        rw [heq]
        exact hxy.reachable
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hC_card_one
      have hx_tail_eq : tailBits x.1 = z := by
        simpa [hz] using hx_tail_mem
      have hy_tail_eq : tailBits y.1 = z := by
        simpa [hz] using hy_tail_mem
      have hxy_val : x.1 = y.1 := by
        calc
          x.1 = prependBit (!b) (tailBits x.1) := hx_repr.symm
          _ = prependBit (!b) (tailBits y.1) := by
            rw [hx_tail_eq, hy_tail_eq]
          _ = y.1 := hy_repr
      exact hxy.ne (Subtype.ext hxy_val)

/--
Below `2n - 2` deleted vertices, every scheduled matchingScheduled hypercube remains
connected or has an isolated surviving vertex.
-/
theorem matchingScheduleCube_connected_or_exists_isolated_after_few_deletions
    (schedule : MatchingSchedule) {n : ℕ}
    (hn : 2 ≤ n) (R : Set (HypercubeVertex n))
    (hR : R.ncard < 2 * n - 2) :
    (SimpleGraph.induce Rᶜ
      (matchingScheduleCube schedule n)).Connected ∨
      ∃ x : ↥(Rᶜ), ∀ y : ↥(Rᶜ),
        ¬(SimpleGraph.induce Rᶜ
          (matchingScheduleCube schedule n)).Adj x y := by
  obtain ⟨m, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hR' : R.ncard < 2 * m := by omega
  have hsum := ncard_matchingScheduledHalfFaults_add R
  by_cases hfalse :
      (matchingScheduledHalfFaults R false).ncard < m
  · exact
      matchingScheduleCube_connected_or_exists_isolated_of_half_small
        schedule R false hfalse hR'
  · have htrue :
        (matchingScheduledHalfFaults R true).ncard < m := by
      omega
    exact
      matchingScheduleCube_connected_or_exists_isolated_of_half_small
        schedule R true htrue hR'

end TopoProof
