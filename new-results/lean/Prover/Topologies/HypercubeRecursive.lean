import Prover.Topologies.Hypercube
import Prover.Topologies.RecursiveInterconnect

namespace TopoProof

/-- Binary vectors of length `n + 1` as a leading bit and an `n`-bit tail. -/
def hypercubeRecursiveVertexEquiv (n : ℕ) :
    Bool × HypercubeVertex n ≃ HypercubeVertex (n + 1) where
  toFun x := prependBit x.1 x.2
  invFun x := (x 0, tailBits x)
  left_inv := by
    rintro ⟨tag, x⟩
    simp
  right_inv := prependBit_head_tail

/--
The usual recursive hypercube decomposition is an instance of the generic
two-copy perfect-matching interconnection operator.
-/
def recursiveInterconnectHypercubeIso (n : ℕ) :
    recursiveInterconnect (hypercube n) (Equiv.refl _) ≃g
      hypercube (n + 1) where
  toEquiv := hypercubeRecursiveVertexEquiv n
  map_rel_iff' := by
    rintro ⟨xTag, x⟩ ⟨yTag, y⟩
    change
      (hypercube (n + 1)).Adj
          (prependBit xTag x) (prependBit yTag y) ↔
        (recursiveInterconnect (hypercube n) (Equiv.refl _)).Adj
          (xTag, x) (yTag, y)
    cases xTag <;> cases yTag
    · simp only [hypercube_prependBit_adj,
        recursiveInterconnect_adj_same]
    · rw [recursiveInterconnect_adj_false_true, Equiv.refl_apply]
      simpa using
        (hypercube_prependBit_not_adj
          (n := n) false (x := x) (y := y))
    · rw [SimpleGraph.adj_comm]
      rw [recursiveInterconnect_adj_true_false, Equiv.refl_apply]
      simpa using
        (hypercube_prependBit_not_adj
          (n := n) false (x := y) (y := x))
    · simp only [hypercube_prependBit_adj,
        recursiveInterconnect_adj_same]

/-- The generic interconnection connectivity theorem recovers the recursive
connectivity step for hypercubes. -/
theorem hypercube_succ_preconnected_from_recursive
    (n : ℕ) (h : (hypercube n).Preconnected) :
    (hypercube (n + 1)).Preconnected := by
  rw [← (recursiveInterconnectHypercubeIso n).preconnected_iff]
  exact recursiveInterconnect_preconnected
    (hypercube n) (Equiv.refl _) h

end TopoProof
