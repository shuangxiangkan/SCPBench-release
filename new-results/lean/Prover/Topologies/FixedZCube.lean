import Prover.Topologies.TwistedHypercubeContract

namespace TopoProof

/--
The width of Zhu's fixed-parameter permutation `φ_k` on a tail of dimension
`n`: no twist before dimension `k`, a growing twist up to dimension `2k`,
and width `k` thereafter.
-/
def fixedZCubeWidth (k n : ℕ) : ℕ :=
  if n ≤ k then 0 else min k (n - k)

theorem fixedZCubeWidth_disjoint (k n : ℕ) :
    2 * fixedZCubeWidth k n ≤ n := by
  simp only [fixedZCubeWidth]
  split
  · omega
  · have hleft : min k (n - k) ≤ k := Nat.min_le_left _ _
    have hright : min k (n - k) ≤ n - k := Nat.min_le_right _ _
    omega

/-- The fixed-parameter Z-cube schedule from Definition 4.6. -/
def fixedZCubeSchedule (k : ℕ) : TwistSchedule where
  width := fixedZCubeWidth k
  disjoint := fixedZCubeWidth_disjoint k

/-- The fixed-parameter Z-cube `Z_{n,k}`. -/
def fixedZCube (k n : ℕ) :
    SimpleGraph (HypercubeVertex n) :=
  twistedHypercube (fixedZCubeSchedule k) n

instance (k n : ℕ) :
    DecidableRel (fixedZCube k n).Adj :=
  twistedHypercubeDecidableAdj (fixedZCubeSchedule k) n

/-- `Z_{n,k}` in its defining two-copy form. -/
def fixedZCubeRecursiveIso (k n : ℕ) :
    fixedZCube k (n + 1) ≃g
      recursiveInterconnect
        (fixedZCube k n)
        (scheduledTwistEquiv (fixedZCubeSchedule k) n) :=
  twistedHypercubeRecursiveIso (fixedZCubeSchedule k) n

/-- The class-level recursive separator contract specialized to `Z_{n,k}`. -/
noncomputable def fixedZCubeRecursiveTopologyContract (k : ℕ) :
    RecursiveTopologyContract HypercubeVertex (fixedZCube k) := by
  change
    RecursiveTopologyContract HypercubeVertex
      (twistedHypercube (fixedZCubeSchedule k))
  exact twistedHypercubeRecursiveTopologyContract (fixedZCubeSchedule k)

end TopoProof
