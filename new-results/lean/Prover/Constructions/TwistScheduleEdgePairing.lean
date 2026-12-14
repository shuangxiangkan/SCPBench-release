import Prover.Constructions.MatchingScheduleCubeEdgePairing
import Prover.Topologies.TwistedHypercube

namespace TopoProof

/--
A prefix twist commutes with a coordinate flip whenever the coordinate lies
strictly before the trailing partner block.
-/
theorem twistPrefix_flipCoordinate_of_before_partner
    {n k : ℕ} (hk : 2 * k ≤ n)
    (x : HypercubeVertex n) (j : Fin n)
    (hj : j.val < n - k) :
    twistPrefix k hk (flipCoordinate x j) =
      flipCoordinate (twistPrefix k hk x) j := by
  funext i
  by_cases hi : i.val < k
  · let partner := twistPartnerIndex hk i hi
    have hpartner : partner ≠ j := by
      intro h
      have hval := congrArg Fin.val h
      dsimp [partner] at hval
      omega
    by_cases hij : i = j
    · subst i
      cases hxj : x j <;>
        cases hxp : x partner <;>
        simp [twistPrefix, flipCoordinate, hi, hpartner,
          partner, hxj, hxp]
    · simp [twistPrefix, flipCoordinate, hi, hij, hpartner, partner]
  · simp [twistPrefix, flipCoordinate, hi]

end TopoProof
