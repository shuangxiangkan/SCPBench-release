import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Prover.Topologies.TwistedHypercube

namespace TopoProof

/-- The real-valued expression inside Zhu's twist-width ceiling. -/
noncomputable def paperTwistExponent (n : ℕ) : ℝ :=
  Real.logb 2 n - 2 * Real.logb 2 (Real.logb 2 n)

/--
Definition 2.1 of the twisted-hypercube paper. The extra `n = 0` branch is
only the dimension-zero base used by our recursive Lean representation.
-/
noncomputable def paperTwistWidth (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else max 1 ⌈paperTwistExponent n⌉₊

/-- For `n ≥ 6`, the integer half of `n` already dominates `log₂ n`. -/
theorem self_le_two_pow_half {n : ℕ} (hn : 6 ≤ n) :
    n ≤ 2 ^ (n / 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hsmall : n < 8
      · have hn_cases : n = 6 ∨ n = 7 := by omega
        rcases hn_cases with rfl | rfl <;> norm_num
      · have hn2 : 6 ≤ n - 2 := by omega
        have hlt : n - 2 < n := by omega
        have hind := ih (n - 2) hlt hn2
        calc
          n ≤ 2 * (n - 2) := by omega
          _ ≤ 2 * 2 ^ ((n - 2) / 2) :=
            Nat.mul_le_mul_left 2 hind
          _ = 2 ^ (n / 2) := by
            rw [Nat.mul_comm, ← pow_succ]
            congr 1
            omega

theorem logb_two_nat_le_half {n : ℕ} (hn : 6 ≤ n) :
    Real.logb 2 n ≤ (n / 2 : ℕ) := by
  apply (Real.logb_le_iff_le_rpow
    (b := (2 : ℝ)) (x := (n : ℝ))
    (y := ((n / 2 : ℕ) : ℝ))
    (by norm_num) (by positivity)).2
  rw [Real.rpow_natCast]
  exact_mod_cast self_le_two_pow_half hn

theorem one_le_logb_two_nat {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ Real.logb 2 n := by
  apply (Real.le_logb_iff_rpow_le
    (b := (2 : ℝ)) (x := (1 : ℝ))
    (y := (n : ℝ))
    (by norm_num) (by positivity)).2
  norm_num
  exact_mod_cast hn

theorem two_le_logb_two_nat {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ≤ Real.logb 2 n := by
  apply (Real.le_logb_iff_rpow_le
    (b := (2 : ℝ)) (x := (2 : ℝ))
    (y := (n : ℝ))
    (by norm_num) (by positivity)).2
  norm_num
  exact_mod_cast hn

theorem logb_two_nat_le_three {n : ℕ} (hn_pos : 1 ≤ n)
    (hn : n ≤ 8) :
    Real.logb 2 n ≤ (3 : ℝ) := by
  apply (Real.logb_le_iff_le_rpow
    (b := (2 : ℝ)) (x := (n : ℝ))
    (y := (3 : ℝ))
    (by norm_num) (by positivity)).2
  norm_num
  exact_mod_cast hn

theorem paperTwistExponent_le_one_of_four_le_of_le_eight
    {n : ℕ} (hn_lower : 4 ≤ n) (hn_upper : n ≤ 8) :
    paperTwistExponent n ≤ 1 := by
  have hlog_pos : (0 : ℝ) < Real.logb 2 n :=
    lt_of_lt_of_le (by norm_num) (two_le_logb_two_nat hn_lower)
  have hinner :
      (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
    apply (Real.le_logb_iff_rpow_le
      (b := (2 : ℝ)) (x := (1 : ℝ))
      (y := Real.logb 2 n)
      (by norm_num) hlog_pos).2
    simpa using two_le_logb_two_nat hn_lower
  dsimp [paperTwistExponent]
  nlinarith [logb_two_nat_le_three (by omega) hn_upper]

theorem sqrt_two_le_three_halves :
    Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem three_halves_le_logb_two_three :
    (3 / 2 : ℝ) ≤ Real.logb 2 3 := by
  apply (Real.le_logb_iff_rpow_le
    (b := (2 : ℝ)) (x := (3 / 2 : ℝ))
    (y := (3 : ℝ))
    (by norm_num) (by norm_num)).2
  rw [Real.rpow_div_two_eq_sqrt 3 (by norm_num : (0 : ℝ) ≤ 2)]
  have hsquare : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hcube :
      (Real.sqrt 2) ^ (3 : ℕ) ≤ (3 : ℝ) := by
    calc
      (Real.sqrt 2) ^ (3 : ℕ) =
        (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hsquare]
      _ ≤ 3 := by nlinarith [sqrt_two_le_three_halves]
  change Real.sqrt 2 ^ ((3 : ℕ) : ℝ) ≤ (3 : ℝ)
  rw [Real.rpow_natCast]
  exact hcube

theorem half_le_logb_two_logb_two_three :
    (1 / 2 : ℝ) ≤ Real.logb 2 (Real.logb 2 3) := by
  have hlog_pos : (0 : ℝ) < Real.logb 2 3 :=
    Real.logb_pos (by norm_num) (by norm_num)
  apply (Real.le_logb_iff_rpow_le
    (b := (2 : ℝ)) (x := (1 / 2 : ℝ))
    (y := Real.logb 2 3)
    (by norm_num) hlog_pos).2
  rw [Real.rpow_div_two_eq_sqrt 1 (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.rpow_one]
  exact sqrt_two_le_three_halves.trans
    three_halves_le_logb_two_three

theorem logb_two_three_le_two :
    Real.logb 2 3 ≤ (2 : ℝ) := by
  apply (Real.logb_le_iff_le_rpow
    (b := (2 : ℝ)) (x := (3 : ℝ))
    (y := (2 : ℝ))
    (by norm_num) (by norm_num)).2
  norm_num

theorem paperTwistExponent_three_le_one :
    paperTwistExponent 3 ≤ 1 := by
  dsimp [paperTwistExponent]
  nlinarith [
    half_le_logb_two_logb_two_three,
    logb_two_three_le_two
  ]

theorem paperTwistExponent_le_half {n : ℕ} (hn : 6 ≤ n) :
    paperTwistExponent n ≤ (n / 2 : ℕ) := by
  have hlog : (0 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) :=
    Real.logb_nonneg (by norm_num) (one_le_logb_two_nat (by omega))
  dsimp [paperTwistExponent]
  nlinarith [logb_two_nat_le_half hn]

theorem paperTwistWidth_le_half_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    paperTwistWidth n ≤ n / 2 := by
  rw [paperTwistWidth, if_neg (by omega)]
  apply max_le
  · omega
  · exact Nat.ceil_le.mpr (paperTwistExponent_le_half hn)

@[simp]
theorem paperTwistWidth_zero : paperTwistWidth 0 = 0 := by
  simp [paperTwistWidth]

@[simp]
theorem paperTwistWidth_one : paperTwistWidth 1 = 0 := by
  simp [paperTwistWidth]

@[simp]
theorem paperTwistWidth_two : paperTwistWidth 2 = 1 := by
  simp [paperTwistWidth, paperTwistExponent]

@[simp]
theorem paperTwistWidth_three : paperTwistWidth 3 = 1 := by
  rw [paperTwistWidth, if_neg (by omega)]
  apply le_antisymm
  · exact max_le le_rfl <| Nat.ceil_le.mpr <| by
      simpa using paperTwistExponent_three_le_one
  · exact le_max_left 1 _

@[simp]
theorem paperTwistWidth_four : paperTwistWidth 4 = 1 := by
  rw [paperTwistWidth, if_neg (by omega)]
  apply le_antisymm
  · exact max_le le_rfl <|
      Nat.ceil_le.mpr <| by
        simpa using
          (paperTwistExponent_le_one_of_four_le_of_le_eight (n := 4)
            (by omega) (by omega))
  · exact le_max_left 1 _

@[simp]
theorem paperTwistWidth_five : paperTwistWidth 5 = 1 := by
  rw [paperTwistWidth, if_neg (by omega)]
  apply le_antisymm
  · exact max_le le_rfl <|
      Nat.ceil_le.mpr <| by
        simpa using
          (paperTwistExponent_le_one_of_four_le_of_le_eight (n := 5)
            (by omega) (by omega))
  · exact le_max_left 1 _

/-- The paper's logarithmic width always selects two disjoint bit blocks. -/
theorem paperTwistWidth_disjoint (n : ℕ) :
    2 * paperTwistWidth n ≤ n := by
  by_cases hn : 6 ≤ n
  · have hwidth := paperTwistWidth_le_half_of_six_le hn
    omega
  · have hcases :
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by
      omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num

/-- The exact twist schedule from Definition 2.1 of the paper. -/
noncomputable def paperTwistSchedule : TwistSchedule where
  width := paperTwistWidth
  disjoint := paperTwistWidth_disjoint

/-- The paper's suffix permutation at recursive level `n`. -/
noncomputable def paperTwistEquiv (n : ℕ) :
    HypercubeVertex n ≃ HypercubeVertex n :=
  scheduledTwistEquiv paperTwistSchedule n

/--
The twisted hypercube defined by Zhu's logarithmic twist schedule and
two-copy recursive matching.
-/
noncomputable def paperTwistedHypercube (n : ℕ) :
    SimpleGraph (HypercubeVertex n) :=
  twistedHypercube paperTwistSchedule n

/-- Decidable adjacency inherited from the scheduled recursive definition. -/
noncomputable instance paperTwistedHypercubeDecidableAdj (n : ℕ) :
    DecidableRel (paperTwistedHypercube n).Adj :=
  twistedHypercubeDecidableAdj paperTwistSchedule n

/-- The paper topology satisfies its two-copy recursive definition. -/
noncomputable def paperTwistedHypercubeRecursiveIso (n : ℕ) :
    paperTwistedHypercube (n + 1) ≃g
      recursiveInterconnect
        (paperTwistedHypercube n)
        (paperTwistEquiv n) :=
  twistedHypercubeRecursiveIso paperTwistSchedule n

@[simp]
theorem paperTwistedHypercube_prependBit_adj_same
    (n : ℕ) (tag : Bool) (x y : HypercubeVertex n) :
    (paperTwistedHypercube (n + 1)).Adj
        (prependBit tag x) (prependBit tag y) ↔
      (paperTwistedHypercube n).Adj x y :=
  twistedHypercube_prependBit_adj_same
    paperTwistSchedule n tag x y

@[simp]
theorem paperTwistedHypercube_prependBit_adj_cross
    (n : ℕ) (x y : HypercubeVertex n) :
    (paperTwistedHypercube (n + 1)).Adj
        (prependBit false x) (prependBit true y) ↔
      paperTwistEquiv n x = y :=
  twistedHypercube_prependBit_adj_cross
    paperTwistSchedule n x y

/-- Every paper twisted hypercube is preconnected. -/
theorem paperTwistedHypercube_preconnected (n : ℕ) :
    (paperTwistedHypercube n).Preconnected :=
  twistedHypercube_preconnected paperTwistSchedule n

/-- Every vertex of the paper's `TQ_n` has degree `n`. -/
theorem paperTwistedHypercube_degree
    (n : ℕ) (x : HypercubeVertex n) :
    (paperTwistedHypercube n).degree x = n :=
  twistedHypercube_degree paperTwistSchedule n x

/-- Every vertex neighborhood in the paper's twisted hypercube is independent. -/
theorem paperTwistedHypercube_neighbors_not_adj
    (n : ℕ) (x y z : HypercubeVertex n)
    (hxy : (paperTwistedHypercube n).Adj x y)
    (hxz : (paperTwistedHypercube n).Adj x z) :
    ¬(paperTwistedHypercube n).Adj y z :=
  twistedHypercube_neighbors_not_adj
    paperTwistSchedule n x y z hxy hxz

/-- Distinct vertices of the paper's `TQ_n` have at most two common neighbors. -/
theorem paperTwistedHypercube_commonNeighbors_card_le_two
    (n : ℕ) (x y : HypercubeVertex n) (hxy : x ≠ y) :
    Fintype.card
      ((paperTwistedHypercube n).commonNeighbors x y) ≤ 2 :=
  twistedHypercube_commonNeighbors_card_le_two
    paperTwistSchedule n x y hxy

end TopoProof
