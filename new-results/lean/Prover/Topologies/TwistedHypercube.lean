import Mathlib.Combinatorics.SimpleGraph.Maps
import Prover.Topologies.HypercubeRecursive

namespace TopoProof

/--
A schedule selects how many leading coordinates are twisted at each recursive
level. The selected leading block and its partner block must be disjoint.
-/
structure TwistSchedule where
  width : ℕ → ℕ
  disjoint : ∀ n, 2 * width n ≤ n

/--
The coordinate paired with a leading coordinate `i`. For a vector of length
`n`, the first `k` coordinates are paired with the final `k` coordinates.
-/
def twistPartnerIndex {n k : ℕ} (hk : 2 * k ≤ n)
    (i : Fin n) (hi : i.val < k) : Fin n :=
  ⟨n - k + i.val, by omega⟩

@[simp]
theorem twistPartnerIndex_val {n k : ℕ} (hk : 2 * k ≤ n)
    (i : Fin n) (hi : i.val < k) :
    (twistPartnerIndex hk i hi).val = n - k + i.val :=
  rfl

theorem twistPartnerIndex_not_leading {n k : ℕ}
    (hk : 2 * k ≤ n) (i : Fin n) (hi : i.val < k) :
    ¬(twistPartnerIndex hk i hi).val < k := by
  simp only [twistPartnerIndex_val]
  omega

/--
The suffix permutation used in the recursive definition of twisted
hypercubes: each leading bit is XORed with its paired trailing bit, while all
other bits are unchanged.
-/
def twistPrefix {n : ℕ} (k : ℕ) (hk : 2 * k ≤ n)
    (x : HypercubeVertex n) : HypercubeVertex n :=
  fun i =>
    if hi : i.val < k then
      Bool.xor (x i) (x (twistPartnerIndex hk i hi))
    else
      x i

@[simp]
theorem twistPrefix_zero {n k : ℕ} (hk : 2 * k ≤ n) :
    twistPrefix k hk (zeroVertex n) = zeroVertex n := by
  funext i
  by_cases hi : i.val < k <;>
    simp [twistPrefix, hi, zeroVertex]

/--
The twist fixes the first unit vector. This is the local fact behind the
three-vertex paths joining two consecutive neighbors of the zero vertex.
-/
@[simp]
theorem twistPrefix_firstBasis {n k : ℕ} (hk : 2 * k ≤ n + 1) :
    twistPrefix k hk
        (flipCoordinate (zeroVertex (n + 1)) 0) =
      flipCoordinate (zeroVertex (n + 1)) 0 := by
  funext i
  by_cases hi : i.val < k
  · have hpartner :
        twistPartnerIndex hk i hi ≠ (0 : Fin (n + 1)) := by
      apply Fin.ne_of_val_ne
      simp only [twistPartnerIndex_val, Fin.val_zero]
      omega
    by_cases hizero : i = 0
    · subst i
      simp [twistPrefix, flipCoordinate, zeroVertex, hpartner]
    · simp [twistPrefix, hi, flipCoordinate, zeroVertex, hizero, hpartner]
  · simp [twistPrefix, hi]

@[simp]
theorem twistPrefix_of_not_leading {n k : ℕ} (hk : 2 * k ≤ n)
    (x : HypercubeVertex n) (i : Fin n) (hi : ¬i.val < k) :
    twistPrefix k hk x i = x i := by
  simp [twistPrefix, hi]

@[simp]
theorem twistPrefix_of_leading {n k : ℕ} (hk : 2 * k ≤ n)
    (x : HypercubeVertex n) (i : Fin n) (hi : i.val < k) :
    twistPrefix k hk x i =
      Bool.xor (x i) (x (twistPartnerIndex hk i hi)) := by
  simp [twistPrefix, hi]

/-- Applying the paper's prefix twist twice restores the original vector. -/
theorem twistPrefix_involutive {n k : ℕ} (hk : 2 * k ≤ n) :
    Function.Involutive (twistPrefix k hk) := by
  intro x
  funext i
  by_cases hi : i.val < k
  · have hj :
        ¬(twistPartnerIndex hk i hi).val < k :=
      twistPartnerIndex_not_leading hk i hi
    rw [twistPrefix_of_leading hk (twistPrefix k hk x) i hi]
    rw [twistPrefix_of_leading hk x i hi]
    rw [twistPrefix_of_not_leading
      hk x (twistPartnerIndex hk i hi) hj]
    cases x i <;>
      cases x (twistPartnerIndex hk i hi) <;>
      rfl
  · simp [twistPrefix, hi]

/-- The prefix twist bundled as the perfect-matching equivalence. -/
def twistPrefixEquiv {n : ℕ} (k : ℕ) (hk : 2 * k ≤ n) :
    HypercubeVertex n ≃ HypercubeVertex n :=
  (twistPrefix_involutive hk).toPerm (twistPrefix k hk)

@[simp]
theorem twistPrefixEquiv_apply {n : ℕ} (k : ℕ) (hk : 2 * k ≤ n)
    (x : HypercubeVertex n) :
    twistPrefixEquiv k hk x = twistPrefix k hk x :=
  rfl

/-- The matching permutation selected by a twist schedule at level `n`. -/
def scheduledTwistEquiv (schedule : TwistSchedule) (n : ℕ) :
    HypercubeVertex n ≃ HypercubeVertex n :=
  twistPrefixEquiv (schedule.width n) (schedule.disjoint n)

@[simp]
theorem scheduledTwistEquiv_zero
    (schedule : TwistSchedule) (n : ℕ) :
    scheduledTwistEquiv schedule n (zeroVertex n) = zeroVertex n := by
  simp [scheduledTwistEquiv]

@[simp]
theorem scheduledTwistEquiv_firstBasis
    (schedule : TwistSchedule) (n : ℕ) :
    scheduledTwistEquiv schedule (n + 1)
        (flipCoordinate (zeroVertex (n + 1)) 0) =
      flipCoordinate (zeroVertex (n + 1)) 0 := by
  exact twistPrefix_firstBasis (schedule.disjoint (n + 1))

/--
The binary vertex with ones in consecutive coordinates `i` and `i + 1`.
The recursive presentation mirrors the two-copy decomposition used below.
-/
def consecutiveBasisCenter :
    (n : ℕ) → Fin n → HypercubeVertex (n + 1)
  | 0, i => Fin.elim0 i
  | n + 1, i =>
      Fin.cases
        (prependBit true
          (flipCoordinate (zeroVertex (n + 1)) 0))
        (fun j => prependBit false (consecutiveBasisCenter n j))
        i

@[simp]
theorem consecutiveBasisCenter_zero (n : ℕ) :
    consecutiveBasisCenter (n + 1) 0 =
      prependBit true
        (flipCoordinate (zeroVertex (n + 1)) 0) := by
  rfl

@[simp]
theorem consecutiveBasisCenter_succ {n : ℕ} (i : Fin n) :
    consecutiveBasisCenter (n + 1) i.succ =
      prependBit false (consecutiveBasisCenter n i) := by
  rfl

/--
The recursive twisted-cube family associated with a schedule. Dimension zero
is a singleton. Dimension `n + 1` consists of two copies of dimension `n`,
joined by the schedule's perfect matching.
-/
def twistedHypercube (schedule : TwistSchedule) :
    (n : ℕ) → SimpleGraph (HypercubeVertex n)
  | 0 => ⊥
  | n + 1 =>
      (recursiveInterconnect
          (twistedHypercube schedule n)
          (scheduledTwistEquiv schedule n)).comap
        (hypercubeRecursiveVertexEquiv n).symm

/-- Computable adjacency for every graph in a scheduled twisted-cube family. -/
@[reducible] def twistedHypercubeDecidableAdj
    (schedule : TwistSchedule) :
    ∀ n : ℕ, DecidableRel (twistedHypercube schedule n).Adj
  | 0 => fun x y => by
      exact isFalse (by simp [twistedHypercube])
  | n + 1 => by
      letI : DecidableRel (twistedHypercube schedule n).Adj :=
        twistedHypercubeDecidableAdj schedule n
      change DecidableRel
        ((recursiveInterconnect
          (twistedHypercube schedule n)
          (scheduledTwistEquiv schedule n)).comap
            (hypercubeRecursiveVertexEquiv n).symm).Adj
      exact inferInstance

instance (schedule : TwistSchedule) (n : ℕ) :
    DecidableRel (twistedHypercube schedule n).Adj :=
  twistedHypercubeDecidableAdj schedule n

/-- The recursive definition exposed as a graph isomorphism. -/
def twistedHypercubeRecursiveIso (schedule : TwistSchedule) (n : ℕ) :
    twistedHypercube schedule (n + 1) ≃g
      recursiveInterconnect
        (twistedHypercube schedule n)
        (scheduledTwistEquiv schedule n) := by
  simpa [twistedHypercube] using
    SimpleGraph.Iso.comap
      (hypercubeRecursiveVertexEquiv n).symm
      (recursiveInterconnect
        (twistedHypercube schedule n)
        (scheduledTwistEquiv schedule n))

@[simp]
theorem twistedHypercube_prependBit_adj_same
    (schedule : TwistSchedule) (n : ℕ) (tag : Bool)
    (x y : HypercubeVertex n) :
    (twistedHypercube schedule (n + 1)).Adj
        (prependBit tag x) (prependBit tag y) ↔
      (twistedHypercube schedule n).Adj x y := by
  change
    (recursiveInterconnect
      (twistedHypercube schedule n)
      (scheduledTwistEquiv schedule n)).Adj
        ((hypercubeRecursiveVertexEquiv n).symm (prependBit tag x))
        ((hypercubeRecursiveVertexEquiv n).symm (prependBit tag y)) ↔ _
  simp [hypercubeRecursiveVertexEquiv]

@[simp]
theorem twistedHypercube_prependBit_adj_cross
    (schedule : TwistSchedule) (n : ℕ)
    (x y : HypercubeVertex n) :
    (twistedHypercube schedule (n + 1)).Adj
        (prependBit false x) (prependBit true y) ↔
      scheduledTwistEquiv schedule n x = y := by
  change
    (recursiveInterconnect
      (twistedHypercube schedule n)
      (scheduledTwistEquiv schedule n)).Adj
        ((hypercubeRecursiveVertexEquiv n).symm (prependBit false x))
        ((hypercubeRecursiveVertexEquiv n).symm (prependBit true y)) ↔ _
  simp [hypercubeRecursiveVertexEquiv]

/--
At the all-zero anchor, every schedule has exactly the ordinary hypercube
neighbors. The schedule only changes edges farther away from this anchor.
-/
theorem twistedHypercube_zero_adj_iff_hypercube_zero_adj
    (schedule : TwistSchedule) :
    ∀ (n : ℕ) (x : HypercubeVertex n),
      (twistedHypercube schedule n).Adj (zeroVertex n) x ↔
        (hypercube n).Adj (zeroVertex n) x := by
  intro n
  induction n with
  | zero =>
      intro x
      have hx : x = zeroVertex 0 := Subsingleton.elim _ _
      subst x
      simp
  | succ n ih =>
      intro x
      rw [zeroVertex_succ_bits, ← prependBit_head_tail x]
      cases hx : x 0
      · simpa only [
          twistedHypercube_prependBit_adj_same,
          hypercube_prependBit_adj
        ] using ih (tailBits x)
      · rw [twistedHypercube_prependBit_adj_cross]
        simpa using
          (hypercube_prependBit_not_adj
            (n := n) false
            (x := zeroVertex n) (y := tailBits x)).symm

theorem twistedHypercube_zero_adj_flipCoordinate
    (schedule : TwistSchedule) {n : ℕ} (i : Fin n) :
    (twistedHypercube schedule n).Adj
      (zeroVertex n) (flipCoordinate (zeroVertex n) i) := by
  apply
    (twistedHypercube_zero_adj_iff_hypercube_zero_adj
      schedule n _).mpr
  exact hypercube_adj_flipCoordinate _ _

/--
The consecutive two-one vertex is adjacent to both corresponding zero
neighbors. Thus each consecutive coordinate pair supports a `K_{1,2}` copy.
-/
theorem twistedHypercube_consecutiveBasisCenter_adj
    (schedule : TwistSchedule) :
    ∀ (n : ℕ) (i : Fin n),
      (twistedHypercube schedule (n + 1)).Adj
          (consecutiveBasisCenter n i)
          (flipCoordinate (zeroVertex (n + 1)) i.castSucc) ∧
        (twistedHypercube schedule (n + 1)).Adj
          (consecutiveBasisCenter n i)
          (flipCoordinate (zeroVertex (n + 1)) i.succ) := by
  intro n
  induction n with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.castSucc_zero]
        simp only [
          consecutiveBasisCenter_zero,
          flipCoordinate_zeroVertex_zero,
          flipCoordinate_zeroVertex_succ
        ]
        constructor
        · apply
            (twistedHypercube_prependBit_adj_same
              schedule (n + 1) true _ _).mpr
          exact
            (twistedHypercube_zero_adj_flipCoordinate
              schedule (0 : Fin (n + 1))).symm
        · rw [SimpleGraph.adj_comm]
          apply
            (twistedHypercube_prependBit_adj_cross
              schedule (n + 1) _ _).mpr
          simpa only [flipCoordinate_zeroVertex_zero] using
            scheduledTwistEquiv_firstBasis schedule n
      · rw [Fin.castSucc_succ]
        simpa only [
          consecutiveBasisCenter_succ,
          flipCoordinate_zeroVertex_succ,
          twistedHypercube_prependBit_adj_same
        ] using ih j

/-- A consecutive two-one center is never the all-zero anchor. -/
theorem consecutiveBasisCenter_ne_zero :
    ∀ (n : ℕ) (i : Fin n),
      consecutiveBasisCenter n i ≠ zeroVertex (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ n ih =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h
        have hhead := congrFun h 0
        simp at hhead
      · intro h
        apply ih j
        apply prependBit_injective false
        simpa only [
          consecutiveBasisCenter_succ,
          zeroVertex_succ_bits
        ] using h

/-- Every graph generated by a valid twist schedule is preconnected. -/
theorem twistedHypercube_preconnected (schedule : TwistSchedule) :
    ∀ n, (twistedHypercube schedule n).Preconnected := by
  intro n
  induction n with
  | zero =>
      exact SimpleGraph.Preconnected.of_subsingleton
  | succ n ih =>
      rw [(twistedHypercubeRecursiveIso schedule n).preconnected_iff]
      exact recursiveInterconnect_preconnected
        (twistedHypercube schedule n)
        (scheduledTwistEquiv schedule n)
        ih

/-- Every scheduled twisted hypercube has degree equal to its dimension. -/
theorem twistedHypercube_degree (schedule : TwistSchedule) :
    ∀ (n : ℕ) (x : HypercubeVertex n),
      (twistedHypercube schedule n).degree x = n := by
  classical
  intro n
  induction n with
  | zero =>
      intro x
      simp [twistedHypercube, SimpleGraph.degree]
  | succ n ih =>
      intro x
      let e := twistedHypercubeRecursiveIso schedule n
      have he : e x = (x 0, tailBits x) := rfl
      calc
        (twistedHypercube schedule (n + 1)).degree x =
            (recursiveInterconnect
              (twistedHypercube schedule n)
              (scheduledTwistEquiv schedule n)).degree (e x) := by
          exact (e.degree_eq x).symm
        _ =
            (twistedHypercube schedule n).degree (tailBits x) + 1 := by
          rw [he]
          exact
            recursiveInterconnect_degree
              (twistedHypercube schedule n)
              (scheduledTwistEquiv schedule n)
              (x 0) (tailBits x)
        _ = n + 1 := by rw [ih]

/--
Every neighborhood in a scheduled twisted hypercube is independent.
Equivalently, the graph is triangle-free, in the exact local form used by
the star-capacity lower bound.
-/
theorem twistedHypercube_neighbors_not_adj
    (schedule : TwistSchedule) :
    ∀ (n : ℕ) (x y z : HypercubeVertex n),
      (twistedHypercube schedule n).Adj x y →
      (twistedHypercube schedule n).Adj x z →
      ¬(twistedHypercube schedule n).Adj y z := by
  intro n
  induction n with
  | zero =>
      intro x y z hxy
      simp [twistedHypercube] at hxy
  | succ n ih =>
      intro x y z hxy hxz hyz
      let e := twistedHypercubeRecursiveIso schedule n
      exact
        recursiveInterconnect_neighbors_not_adj
          (twistedHypercube schedule n)
          (scheduledTwistEquiv schedule n)
          ih
          (e x) (e y) (e z)
          (e.map_rel_iff.mpr hxy)
          (e.map_rel_iff.mpr hxz)
          (e.map_rel_iff.mpr hyz)

/--
Any two distinct vertices in a scheduled twisted hypercube have at most two
common neighbors.
-/
theorem twistedHypercube_commonNeighbors_card_le_two
    (schedule : TwistSchedule) :
    ∀ (n : ℕ) (x y : HypercubeVertex n), x ≠ y →
      Fintype.card
        ((twistedHypercube schedule n).commonNeighbors x y) ≤ 2 := by
  classical
  intro n
  induction n with
  | zero =>
      intro x y hxy
      exact False.elim <| hxy <| Subsingleton.elim _ _
  | succ n ih =>
      intro x y hxy
      let e := twistedHypercubeRecursiveIso schedule n
      let commonEquiv :
          (twistedHypercube schedule (n + 1)).commonNeighbors x y ≃
            (recursiveInterconnect
              (twistedHypercube schedule n)
              (scheduledTwistEquiv schedule n)).commonNeighbors
                (e x) (e y) :=
        { toFun := fun z =>
            ⟨e z.1, by
              exact ⟨
                e.map_rel_iff.mpr z.2.1,
                e.map_rel_iff.mpr z.2.2
              ⟩⟩
          invFun := fun z =>
            ⟨e.symm z.1, by
              constructor
              · simpa using e.symm.map_rel_iff.mpr z.2.1
              · simpa using e.symm.map_rel_iff.mpr z.2.2⟩
          left_inv := by
            intro z
            apply Subtype.ext
            simp
          right_inv := by
            intro z
            apply Subtype.ext
            simp }
      calc
        Fintype.card
            ((twistedHypercube schedule (n + 1)).commonNeighbors x y) =
            Fintype.card
              ((recursiveInterconnect
                (twistedHypercube schedule n)
                (scheduledTwistEquiv schedule n)).commonNeighbors
                  (e x) (e y)) :=
          Fintype.card_congr commonEquiv
        _ ≤ 2 :=
          recursiveInterconnect_commonNeighbors_card_le_two
            (twistedHypercube schedule n)
            (scheduledTwistEquiv schedule n)
            ih
            (e x) (e y)
            (fun h => hxy (e.injective h))

end TopoProof
