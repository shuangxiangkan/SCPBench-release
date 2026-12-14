import Prover.Topologies.TwistedHypercubeContract

namespace TopoProof

/--
The matching width in the recursive definition of the spined cube. The two
smallest tail dimensions use the identity, dimensions two and three twist one
pair, and every larger tail twists two disjoint pairs.
-/
def spinedCubeWidth (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n ≤ 3 then 1 else 2

theorem spinedCubeWidth_disjoint (n : ℕ) :
    2 * spinedCubeWidth n ≤ n := by
  by_cases hsmall : n ≤ 1
  · simp [spinedCubeWidth, hsmall]
  · by_cases hmedium : n ≤ 3
    · simp [spinedCubeWidth, hsmall, hmedium]
      omega
    · simp [spinedCubeWidth, hsmall, hmedium]
      omega

/-- The spined-cube cross matching at every recursive level. -/
def spinedCubeSchedule : TwistSchedule where
  width := spinedCubeWidth
  disjoint := spinedCubeWidth_disjoint

@[simp]
theorem spinedCubeWidth_zero :
    spinedCubeWidth 0 = 0 := by
  simp [spinedCubeWidth]

@[simp]
theorem spinedCubeWidth_one :
    spinedCubeWidth 1 = 0 := by
  simp [spinedCubeWidth]

@[simp]
theorem spinedCubeWidth_two :
    spinedCubeWidth 2 = 1 := by
  simp [spinedCubeWidth]

@[simp]
theorem spinedCubeWidth_three :
    spinedCubeWidth 3 = 1 := by
  simp [spinedCubeWidth]

theorem spinedCubeWidth_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    spinedCubeWidth n = 2 := by
  have hsmall : ¬n ≤ 1 := by omega
  have hmedium : ¬n ≤ 3 := by omega
  simp [spinedCubeWidth, hsmall, hmedium]

/-- The n-dimensional spined cube `SQ_n`. -/
def spinedCube (n : ℕ) :
    SimpleGraph (HypercubeVertex n) :=
  twistedHypercube spinedCubeSchedule n

instance (n : ℕ) :
    DecidableRel (spinedCube n).Adj :=
  twistedHypercubeDecidableAdj spinedCubeSchedule n

/-- `SQ_n` in its defining two-copy form. -/
def spinedCubeRecursiveIso (n : ℕ) :
    spinedCube (n + 1) ≃g
      recursiveInterconnect
        (spinedCube n)
        (scheduledTwistEquiv spinedCubeSchedule n) :=
  twistedHypercubeRecursiveIso spinedCubeSchedule n

/-- The class-level recursive separator contract specialized to spined cubes. -/
noncomputable def spinedCubeRecursiveTopologyContract :
    RecursiveTopologyContract HypercubeVertex spinedCube := by
  change
    RecursiveTopologyContract HypercubeVertex
      (twistedHypercube spinedCubeSchedule)
  exact twistedHypercubeRecursiveTopologyContract spinedCubeSchedule

end TopoProof
