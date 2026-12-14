import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card.Arithmetic

namespace TopoProof

/-- Vertices of the `n`-dimensional hypercube. -/
abbrev HypercubeVertex (n : ℕ) :=
  Fin n → Bool

/-- The all-zero hypercube vertex. -/
def zeroVertex (n : ℕ) : HypercubeVertex n :=
  fun _ => false

/-- Coordinates on which two hypercube vertices differ. -/
def differingCoordinates {n : ℕ}
    (x y : HypercubeVertex n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ y i

/-- Flip one coordinate of a hypercube vertex. -/
def flipCoordinate {n : ℕ}
    (x : HypercubeVertex n) (i : Fin n) : HypercubeVertex n :=
  fun j => if j = i then !(x j) else x j

@[simp]
theorem flipCoordinate_self {n : ℕ}
    (x : HypercubeVertex n) (i : Fin n) :
    flipCoordinate x i i = !(x i) := by
  simp [flipCoordinate]

@[simp]
theorem flipCoordinate_of_ne {n : ℕ}
    (x : HypercubeVertex n) {i j : Fin n} (h : j ≠ i) :
    flipCoordinate x i j = x j := by
  simp [flipCoordinate, h]

theorem differingCoordinates_comm {n : ℕ}
    (x y : HypercubeVertex n) :
    differingCoordinates x y = differingCoordinates y x := by
  ext i
  simp [differingCoordinates, ne_comm]

/--
The `n`-dimensional hypercube. Two bit vectors are adjacent when they differ
in exactly one coordinate.
-/
def hypercube (n : ℕ) : SimpleGraph (HypercubeVertex n) :=
  SimpleGraph.fromRel fun x y => (differingCoordinates x y).card = 1

@[simp]
theorem hypercube_adj {n : ℕ} {x y : HypercubeVertex n} :
    (hypercube n).Adj x y ↔ (differingCoordinates x y).card = 1 := by
  rw [hypercube, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [differingCoordinates_comm] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro hxy
    subst y
    simp [differingCoordinates] at h

/-- Computable adjacency for every finite hypercube. -/
@[reducible] def hypercubeDecidableAdj (n : ℕ) :
    DecidableRel (hypercube n).Adj := by
  intro x y
  apply decidable_of_iff
    ((differingCoordinates x y).card = 1)
  exact hypercube_adj.symm

instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  hypercubeDecidableAdj n

@[simp]
theorem differingCoordinates_flipCoordinate {n : ℕ}
    (x : HypercubeVertex n) (i : Fin n) :
    differingCoordinates x (flipCoordinate x i) = {i} := by
  ext j
  by_cases h : j = i
  · subst j
    simp [differingCoordinates]
  · simp [differingCoordinates, flipCoordinate, h]

@[simp]
theorem hypercube_adj_flipCoordinate {n : ℕ}
    (x : HypercubeVertex n) (i : Fin n) :
    (hypercube n).Adj x (flipCoordinate x i) := by
  simp

theorem flipCoordinate_injective {n : ℕ}
    (x : HypercubeVertex n) :
    Function.Injective (flipCoordinate x) := by
  intro i j hij
  by_contra hne
  have hvalue := congrFun hij i
  simp [flipCoordinate, hne] at hvalue

theorem flipCoordinate_ne_self {n : ℕ}
    (x : HypercubeVertex n) (i : Fin n) :
    flipCoordinate x i ≠ x :=
  (hypercube_adj_flipCoordinate x i).ne'

/-- Flips at distinct coordinates commute. -/
theorem flipCoordinate_comm {n : ℕ}
    (x : HypercubeVertex n) {i j : Fin n} (hij : i ≠ j) :
    flipCoordinate (flipCoordinate x i) j =
      flipCoordinate (flipCoordinate x j) i := by
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  all_goals simp [flipCoordinate, hki, hkj, hij, hij.symm] at *

/-- Flipping two distinct coordinates cannot return to the original vertex. -/
theorem flipCoordinate_flipCoordinate_ne_self {n : ℕ}
    (x : HypercubeVertex n) {i j : Fin n} (hij : i ≠ j) :
    flipCoordinate (flipCoordinate x i) j ≠ x := by
  intro h
  have hi := congrFun h i
  simp [flipCoordinate, hij] at hi

/-- Flipping the same coordinate twice returns to the original vertex. -/
@[simp]
theorem flipCoordinate_flipCoordinate_same {n : ℕ}
    (x : HypercubeVertex n) (i : Fin n) :
    flipCoordinate (flipCoordinate x i) i = x := by
  funext j
  by_cases hji : j = i <;> simp [flipCoordinate, hji]

/--
If two vertices differ in exactly coordinate `i`, the second is obtained by
flipping coordinate `i` of the first.
-/
theorem eq_flipCoordinate_of_differingCoordinates_eq_singleton
    {n : ℕ} {x y : HypercubeVertex n} {i : Fin n}
    (h : differingCoordinates x y = {i}) :
    y = flipCoordinate x i := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [flipCoordinate_self]
    apply Bool.eq_not_iff.mpr
    have hi : i ∈ differingCoordinates x y := by simp [h]
    simpa [differingCoordinates, ne_comm] using hi
  · rw [flipCoordinate_of_ne x hji]
    have hj : j ∉ differingCoordinates x y := by simp [h, hji]
    have hxy : x j = y j := by
      simpa [differingCoordinates, ne_comm] using hj
    exact hxy.symm

/-- Every neighbor in `Q_n` is obtained by flipping one coordinate. -/
theorem exists_eq_flipCoordinate_of_hypercube_adj
    {n : ℕ} {x y : HypercubeVertex n} (h : (hypercube n).Adj x y) :
    ∃ i : Fin n, y = flipCoordinate x i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hypercube_adj.mp h)
  exact ⟨i, eq_flipCoordinate_of_differingCoordinates_eq_singleton hi⟩

/-- Adjacency in a hypercube is equivalently one coordinate flip. -/
theorem hypercube_adj_iff_exists_flipCoordinate
    {n : ℕ} {x y : HypercubeVertex n} :
    (hypercube n).Adj x y ↔
      ∃ i : Fin n, y = flipCoordinate x i := by
  constructor
  · exact exists_eq_flipCoordinate_of_hypercube_adj
  · rintro ⟨i, rfl⟩
    exact hypercube_adj_flipCoordinate x i

/-- Distinct neighbors of one hypercube vertex are never adjacent. -/
theorem hypercube_flip_neighbors_not_adj {n : ℕ}
    (x : HypercubeVertex n) (i j : Fin n) :
    ¬(hypercube n).Adj (flipCoordinate x i) (flipCoordinate x j) := by
  intro h
  obtain ⟨k, hk⟩ := exists_eq_flipCoordinate_of_hypercube_adj h
  by_cases hij : i = j
  · subst j
    exact h.ne rfl
  by_cases hki : k = i
  · subst k
    have hv := congrFun hk j
    simp [flipCoordinate, Ne.symm hij] at hv
  · have hv := congrFun hk i
    simp [flipCoordinate, hij, Ne.symm hki] at hv

/-- Every open neighborhood of a hypercube is an independent set. -/
theorem hypercube_neighbors_not_adj {n : ℕ}
    (x y z : HypercubeVertex n)
    (hxy : (hypercube n).Adj x y)
    (hxz : (hypercube n).Adj x z) :
    ¬(hypercube n).Adj y z := by
  obtain ⟨i, rfl⟩ :=
    exists_eq_flipCoordinate_of_hypercube_adj hxy
  obtain ⟨j, rfl⟩ :=
    exists_eq_flipCoordinate_of_hypercube_adj hxz
  exact hypercube_flip_neighbors_not_adj x i j

/-- Every vertex of `Q_n` has exactly `n` neighbors. -/
theorem ncard_hypercube_neighbors {n : ℕ}
    (x : HypercubeVertex n) :
    ({y : HypercubeVertex n | (hypercube n).Adj x y} : Set _).ncard =
      n := by
  have hneighbors :
      {y : HypercubeVertex n | (hypercube n).Adj x y} =
        Set.range (flipCoordinate x) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_range]
    simpa only [eq_comm] using
      (hypercube_adj_iff_exists_flipCoordinate
        (n := n) (x := x) (y := y))
  rw [hneighbors]
  rw [Set.ncard_range_of_injective (flipCoordinate_injective x)]
  simp

/-- Add one leading bit to a hypercube vertex. -/
def prependBit {n : ℕ} (b : Bool)
    (x : HypercubeVertex n) : HypercubeVertex (n + 1) :=
  Fin.cons b x

/-- Remove the leading bit from a nonzero-dimensional hypercube vertex. -/
def tailBits {n : ℕ}
    (x : HypercubeVertex (n + 1)) : HypercubeVertex n :=
  fun i => x i.succ

@[simp]
theorem zeroVertex_succ_bits (n : ℕ) :
    zeroVertex (n + 1) = prependBit false (zeroVertex n) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp]
theorem prependBit_zero {n : ℕ} (b : Bool) (x : HypercubeVertex n) :
    prependBit b x 0 = b := by
  simp [prependBit]

@[simp]
theorem prependBit_succ {n : ℕ} (b : Bool)
    (x : HypercubeVertex n) (i : Fin n) :
    prependBit b x i.succ = x i := by
  simp [prependBit]

@[simp]
theorem tailBits_prependBit {n : ℕ} (b : Bool)
    (x : HypercubeVertex n) :
    tailBits (prependBit b x) = x := by
  funext i
  simp [tailBits]

@[simp]
theorem prependBit_head_tail {n : ℕ}
    (x : HypercubeVertex (n + 1)) :
    prependBit (x 0) (tailBits x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [tailBits]

theorem prependBit_injective {n : ℕ} (b : Bool) :
    Function.Injective (prependBit (n := n) b) := by
  intro x y h
  simpa using congrArg tailBits h

@[simp]
theorem flipCoordinate_prependBit_succ {n : ℕ}
    (b : Bool) (x : HypercubeVertex n) (i : Fin n) :
    flipCoordinate (prependBit b x) i.succ =
      prependBit b (flipCoordinate x i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hzero : (0 : Fin (n + 1)) ≠ i.succ :=
      ne_of_lt i.succ_pos
    simp [flipCoordinate, hzero]
  · by_cases hki : k = i
    · subst k
      simp [flipCoordinate]
    · simp [flipCoordinate, hki]

@[simp]
theorem flipCoordinate_prependBit_zero {n : ℕ}
    (b : Bool) (x : HypercubeVertex n) :
    flipCoordinate (prependBit b x) 0 =
      prependBit (!b) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flipCoordinate]
  · simp [flipCoordinate, Fin.succ_ne_zero]

@[simp]
theorem flipCoordinate_zeroVertex_zero (n : ℕ) :
    flipCoordinate (zeroVertex (n + 1)) 0 =
      prependBit true (zeroVertex n) := by
  rw [zeroVertex_succ_bits, flipCoordinate_prependBit_zero]
  rfl

@[simp]
theorem flipCoordinate_zeroVertex_succ {n : ℕ} (i : Fin n) :
    flipCoordinate (zeroVertex (n + 1)) i.succ =
      prependBit false (flipCoordinate (zeroVertex n) i) := by
  rw [zeroVertex_succ_bits, flipCoordinate_prependBit_succ]

/-- Two vertices in one half of `Q_(n+1)` are adjacent exactly when their tails are. -/
theorem hypercube_prependBit_adj {n : ℕ} (b : Bool)
    {x y : HypercubeVertex n} :
    (hypercube (n + 1)).Adj (prependBit b x) (prependBit b y) ↔
      (hypercube n).Adj x y := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_flipCoordinate_of_hypercube_adj h
    have hi0 : i ≠ 0 := by
      intro hi0
      subst i
      have hhead := congrFun hi 0
      simp at hhead
    let j : Fin n := i.pred hi0
    refine hypercube_adj_iff_exists_flipCoordinate.mpr ?_
    refine ⟨j, ?_⟩
    apply (prependBit_injective b)
    have hi_succ : j.succ = i := by
      dsimp [j]
      exact Fin.succ_pred i hi0
    rw [hi, ← hi_succ, flipCoordinate_prependBit_succ]
  · intro h
    obtain ⟨i, rfl⟩ :=
      hypercube_adj_iff_exists_flipCoordinate.mp h
    rw [← flipCoordinate_prependBit_succ]
    exact hypercube_adj_flipCoordinate _ _

/-- Vertices in opposite halves are adjacent exactly along the matching. -/
theorem hypercube_prependBit_not_adj {n : ℕ} (b : Bool)
    {x y : HypercubeVertex n} :
    (hypercube (n + 1)).Adj (prependBit b x) (prependBit (!b) y) ↔
      x = y := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_flipCoordinate_of_hypercube_adj h
    have hi0 : i = 0 := by
      by_contra hi0
      have hhead := congrFun hi 0
      have : (0 : Fin (n + 1)) ≠ i := Ne.symm hi0
      simp [flipCoordinate, this] at hhead
    subst i
    rw [flipCoordinate_prependBit_zero] at hi
    exact prependBit_injective (!b) hi.symm
  · rintro rfl
    rw [← flipCoordinate_prependBit_zero]
    exact hypercube_adj_flipCoordinate _ _

/-- Every pair of hypercube vertices is joined by a walk. -/
theorem hypercube_preconnected (n : ℕ) :
    (hypercube n).Preconnected := by
  induction n with
  | zero =>
      intro x y
      have hxy : x = y := Subsingleton.elim x y
      subst y
      exact SimpleGraph.Reachable.refl x
  | succ n ih =>
      intro x y
      let sameHalf :
          hypercube n →g hypercube (n + 1) :=
        {
          toFun := prependBit (x 0)
          map_rel' := fun h =>
            (hypercube_prependBit_adj (x 0)).mpr h
        }
      have htail :
          (hypercube n).Reachable (tailBits x) (tailBits y) :=
        ih (tailBits x) (tailBits y)
      by_cases hhead : x 0 = y 0
      · have hmapped := htail.map sameHalf
        change
          (hypercube (n + 1)).Reachable
            (prependBit (x 0) (tailBits x))
            (prependBit (x 0) (tailBits y)) at hmapped
        have hleft :
            prependBit (x 0) (tailBits x) = x :=
          prependBit_head_tail x
        have hright :
            prependBit (x 0) (tailBits y) = y := by
          rw [hhead]
          exact prependBit_head_tail y
        rw [hleft, hright] at hmapped
        exact hmapped
      · have hyhead : y 0 = !(x 0) := by
          cases hx : x 0 <;> cases hy : y 0 <;> simp_all
        have hfirst :
            (hypercube (n + 1)).Reachable x
              (prependBit (y 0) (tailBits x)) := by
          rw [← prependBit_head_tail x, hyhead]
          exact
            (hypercube_prependBit_not_adj (x 0)).mpr rfl
              |>.reachable
        let otherHalf :
            hypercube n →g hypercube (n + 1) :=
          {
            toFun := prependBit (y 0)
            map_rel' := fun h =>
              (hypercube_prependBit_adj (y 0)).mpr h
          }
        have hsecond := htail.map otherHalf
        change
          (hypercube (n + 1)).Reachable
            (prependBit (y 0) (tailBits x))
            (prependBit (y 0) (tailBits y)) at hsecond
        rw [prependBit_head_tail] at hsecond
        exact hfirst.trans hsecond

/-- Deleting one vertex from a positive-dimensional hypercube leaves it connected. -/
theorem hypercube_connected_after_deleting_vertex
    {n : ℕ} (hn : 1 ≤ n) (z : HypercubeVertex n) :
    (SimpleGraph.induce ({z}ᶜ) (hypercube n)).Connected := by
  obtain ⟨m, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.zero_lt_one.trans_le hn))
  let b : Bool := !(z 0)
  let fullHalf :
      hypercube m →g
        SimpleGraph.induce ({z}ᶜ) (hypercube (m + 1)) :=
    {
      toFun x :=
        ⟨prependBit b x, by
          change prependBit b x ≠ z
          intro h
          have hhead := congrFun h (0 : Fin (m + 1))
          dsimp [b] at hhead
          simp at hhead⟩
      map_rel' := fun h =>
        SimpleGraph.induce_adj.mpr
          ((hypercube_prependBit_adj b).mpr h)
    }
  let anchor := fullHalf (zeroVertex m)
  letI :
      Nonempty ↥(({z} : Set (HypercubeVertex (m + 1)))ᶜ) :=
    ⟨anchor⟩
  refine ⟨?_⟩
  intro u v
  have reachFull :
      ∀ w : ↥(({z} : Set (HypercubeVertex (m + 1)))ᶜ),
        (SimpleGraph.induce ({z}ᶜ) (hypercube (m + 1))).Reachable
          w (fullHalf (tailBits w.1)) := by
    intro w
    by_cases hhead : w.1 0 = b
    · have heq : fullHalf (tailBits w.1) = w := by
        apply Subtype.ext
        change prependBit b (tailBits w.1) = w.1
        rw [← hhead, prependBit_head_tail]
      rw [heq]
    · have hother : w.1 0 = !b :=
        Bool.eq_not_iff.mpr hhead
      let t := tailBits w.1
      apply SimpleGraph.Adj.reachable
      apply SimpleGraph.induce_adj.mpr
      have hwrepr :
          prependBit (!b) t = w.1 := by
        dsimp [t]
        rw [← hother, prependBit_head_tail]
      change
        (hypercube (m + 1)).Adj w.1
          (prependBit b t)
      rw [← hwrepr]
      simpa only [Bool.not_not] using
        ((hypercube_prependBit_not_adj (!b) (x := t) (y := t)).mpr rfl)
  have hmiddle :=
    (hypercube_preconnected m (tailBits u.1) (tailBits v.1)).map
      fullHalf
  exact (reachFull u).trans (hmiddle.trans (reachFull v).symm)

@[simp]
theorem card_hypercubeVertex (n : ℕ) :
    Fintype.card (HypercubeVertex n) = 2 ^ n := by
  simp [HypercubeVertex]

end TopoProof
