import Prover.Topologies.MatchingScheduleCubeContract

namespace TopoProof

/-- Shear the second coordinate by the first coordinate. -/
def varietalShear {n : ℕ}
    (x : HypercubeVertex n) : HypercubeVertex n :=
  fun i =>
    if hi : i.val = 1 then
      Bool.xor (x i) (x ⟨0, by omega⟩)
    else
      x i

@[simp]
theorem varietalShear_zero {n : ℕ} :
    varietalShear (zeroVertex n) = zeroVertex n := by
  funext i
  by_cases hi : i.val = 1 <;>
    simp [varietalShear, hi, zeroVertex]

/-- The varietal shear is an involution. -/
theorem varietalShear_involutive {n : ℕ} :
    Function.Involutive (@varietalShear n) := by
  intro x
  funext i
  by_cases hi : i.val = 1
  · simp [varietalShear, hi]
  · simp [varietalShear, hi]

/--
The transversal map of `VQ_(n+1)`: the shear is used exactly when the tail
dimension is congruent to two modulo three.
-/
def varietalCross (n : ℕ) :
    HypercubeVertex n → HypercubeVertex n :=
  if n % 3 = 2 then varietalShear else id

@[simp]
theorem varietalCross_zero (n : ℕ) :
    varietalCross n (zeroVertex n) = zeroVertex n := by
  unfold varietalCross
  split <;> simp

theorem varietalCross_involutive (n : ℕ) :
    Function.Involutive (varietalCross n) := by
  unfold varietalCross
  split
  · exact varietalShear_involutive
  · intro x
    rfl

/-- The varietal transversal map bundled as a perfect matching. -/
def varietalCrossEquiv (n : ℕ) :
    HypercubeVertex n ≃ HypercubeVertex n :=
  (varietalCross_involutive n).toPerm (varietalCross n)

@[simp]
theorem varietalCrossEquiv_apply (n : ℕ) (x : HypercubeVertex n) :
    varietalCrossEquiv n x = varietalCross n x :=
  rfl

/-- The zero-anchored recursive matching schedule for varietal hypercubes. -/
def varietalHypercubeSchedule : MatchingSchedule where
  cross := varietalCrossEquiv
  zero_fixed := by
    intro n
    simp

/-- The recursively defined varietal hypercube `VQ_n`. -/
def varietalHypercube (n : ℕ) :
    SimpleGraph (HypercubeVertex n) :=
  matchingScheduleCube varietalHypercubeSchedule n

instance (n : ℕ) :
    DecidableRel (varietalHypercube n).Adj :=
  matchingScheduleCubeDecidableAdj varietalHypercubeSchedule n

/-- The paper's defining two-copy decomposition. -/
def varietalHypercubeRecursiveIso (n : ℕ) :
    varietalHypercube (n + 1) ≃g
      recursiveInterconnect
        (varietalHypercube n)
        (varietalCrossEquiv n) :=
  matchingScheduleCubeRecursiveIso varietalHypercubeSchedule n

/-- Every non-first unit vector is fixed by the varietal cross matching. -/
theorem varietalHypercube_stableTailBasis :
    StableTailBasis varietalHypercubeSchedule := by
  intro n i hi
  apply funext
  intro j
  simp only [
    varietalHypercubeSchedule,
    varietalCrossEquiv_apply,
    varietalCross,
  ]
  split
  · simp only [varietalShear]
    split
    · have hzeroi : (⟨0, by omega⟩ : Fin n) ≠ i := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      simp [flipCoordinate, hzeroi, zeroVertex]
    · rfl
  · rfl

/-- The generic recursive separator contract specialized to `VQ_n`. -/
noncomputable def varietalHypercubeRecursiveTopologyContract :
    RecursiveTopologyContract HypercubeVertex varietalHypercube := by
  change
    RecursiveTopologyContract HypercubeVertex
      (matchingScheduleCube varietalHypercubeSchedule)
  exact
    matchingScheduleCubeRecursiveTopologyContract
      varietalHypercubeSchedule

end TopoProof
