import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators

namespace TopoProof

/--
Second-order lower bound for a finite union. Each member has at least `a`
elements and every pair of distinct members overlaps in at most `b` elements.
-/
theorem card_mul_le_card_biUnion_add_pair_overlap
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (A : ι → Finset α) (a b : ℕ)
    (hcard : ∀ i ∈ s, a ≤ (A i).card)
    (hoverlap :
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).card ≤ b) :
    a * s.card ≤
      (s.biUnion A).card + b * Nat.choose s.card 2 := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      have ih' :
          a * s.card ≤
            (s.biUnion A).card + b * Nat.choose s.card 2 := by
        apply ih
        · intro j hj
          exact hcard j (Finset.mem_insert_of_mem hj)
        · intro j hj k hk hjk
          exact hoverlap j (Finset.mem_insert_of_mem hj)
            k (Finset.mem_insert_of_mem hk) hjk
      have hi_card : a ≤ (A i).card :=
        hcard i (Finset.mem_insert_self i s)
      have hinter :
          (A i ∩ s.biUnion A).card ≤ b * s.card := by
        calc
          (A i ∩ s.biUnion A).card ≤
              (s.biUnion fun j => A i ∩ A j).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_inter, Finset.mem_biUnion] at hx ⊢
            obtain ⟨hxi, j, hjs, hxj⟩ := hx
            exact ⟨j, hjs, hxi, hxj⟩
          _ ≤ ∑ j ∈ s, (A i ∩ A j).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ s, b := by
            apply Finset.sum_le_sum
            intro j hj
            exact hoverlap i (Finset.mem_insert_self i s)
              j (Finset.mem_insert_of_mem hj) fun hij => hi (hij ▸ hj)
          _ = b * s.card := by simp [Nat.mul_comm]
      have hunion :
          ((insert i s).biUnion A).card +
              (A i ∩ s.biUnion A).card =
            (s.biUnion A).card + (A i).card := by
        rw [Finset.biUnion_insert, Finset.card_union_add_card_inter]
        ac_rfl
      have hchoose :
          Nat.choose (s.card + 1) 2 =
            s.card + Nat.choose s.card 2 := by
        rw [Nat.choose_succ_succ]
        simp
      rw [Finset.card_insert_of_notMem hi, hchoose, Nat.mul_add]
      rw [Nat.mul_succ]
      simp only [Nat.mul_add] at *
      omega

end TopoProof
