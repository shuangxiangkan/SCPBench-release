import Prover.Structure.Basic
import Mathlib.Data.ENat.Lattice

open Set
open scoped SimpleGraph

namespace TopoProof

universe u v

variable {V : Type u} {W : Type v}

/--
The minimum size of an `H`-structure cut of `G`.

The value is `⊤` when no legal structure cut exists. Using `ℕ∞` makes
that corner case explicit instead of silently assigning an arbitrary number.
-/
noncomputable def structureConnectivity
    (G : SimpleGraph V) (H : SimpleGraph W) : ℕ∞ :=
  sInf {k : ℕ∞ |
    ∃ F : StructureFamily G H, F.IsCut ∧ k = (F.size : ℕ∞)}

/--
The minimum size of an `H`-substructure cut of `G`, or `⊤` if no such cut
exists.
-/
noncomputable def substructureConnectivity
    (G : SimpleGraph V) (H : SimpleGraph W) : ℕ∞ :=
  sInf {k : ℕ∞ |
    ∃ F : SubstructureFamily G H, F.IsCut ∧ k = (F.size : ℕ∞)}

/-- Any concrete legal structure cut certifies an upper bound. -/
theorem structureConnectivity_le
    {G : SimpleGraph V} {H : SimpleGraph W}
    (F : StructureFamily G H) (hF : F.IsCut) :
    structureConnectivity G H ≤ F.size := by
  rw [structureConnectivity]
  apply sInf_le
  exact ⟨F, hF, rfl⟩

/-- A concrete structure cut whose size is at most `k` certifies the bound. -/
theorem structureConnectivity_le_of_cut_size_le
    {G : SimpleGraph V} {H : SimpleGraph W}
    (F : StructureFamily G H) (hF : F.IsCut) {k : ℕ}
    (hsize : F.size ≤ k) :
    structureConnectivity G H ≤ (k : ℕ∞) :=
  (structureConnectivity_le F hF).trans (ENat.coe_le_coe.mpr hsize)

/-- A bound satisfied by every legal structure cut is a lower bound. -/
theorem le_structureConnectivity
    {G : SimpleGraph V} {H : SimpleGraph W}
    (k : ℕ)
    (h : ∀ F : StructureFamily G H, F.IsCut → k ≤ F.size) :
    (k : ℕ∞) ≤ structureConnectivity G H := by
  rw [structureConnectivity]
  apply le_sInf
  intro bound hbound
  rcases hbound with ⟨F, hF, rfl⟩
  exact ENat.coe_le_coe.mpr (h F hF)

/--
A concrete cut of size `k`, together with a lower bound for every legal cut,
establishes the exact structure connectivity.
-/
theorem structureConnectivity_eq_of_cut
    {G : SimpleGraph V} {H : SimpleGraph W}
    (k : ℕ)
    (F : StructureFamily G H)
    (hF : F.IsCut)
    (hsize : F.size = k)
    (hlower : ∀ F' : StructureFamily G H, F'.IsCut → k ≤ F'.size) :
    structureConnectivity G H = (k : ℕ∞) := by
  apply le_antisymm
  · simpa [hsize] using structureConnectivity_le F hF
  · exact le_structureConnectivity k hlower

/-- Any concrete legal substructure cut certifies an upper bound. -/
theorem substructureConnectivity_le
    {G : SimpleGraph V} {H : SimpleGraph W}
    (F : SubstructureFamily G H) (hF : F.IsCut) :
    substructureConnectivity G H ≤ F.size := by
  rw [substructureConnectivity]
  apply sInf_le
  exact ⟨F, hF, rfl⟩

/-- A concrete substructure cut of size at most `k` certifies the bound. -/
theorem substructureConnectivity_le_of_cut_size_le
    {G : SimpleGraph V} {H : SimpleGraph W}
    (F : SubstructureFamily G H) (hF : F.IsCut) {k : ℕ}
    (hsize : F.size ≤ k) :
    substructureConnectivity G H ≤ (k : ℕ∞) :=
  (substructureConnectivity_le F hF).trans
    (ENat.coe_le_coe.mpr hsize)

/-- A bound satisfied by every legal substructure cut is a lower bound. -/
theorem le_substructureConnectivity
    {G : SimpleGraph V} {H : SimpleGraph W}
    (k : ℕ)
    (h : ∀ F : SubstructureFamily G H, F.IsCut → k ≤ F.size) :
    (k : ℕ∞) ≤ substructureConnectivity G H := by
  rw [substructureConnectivity]
  apply le_sInf
  intro bound hbound
  rcases hbound with ⟨F, hF, rfl⟩
  exact ENat.coe_le_coe.mpr (h F hF)

/--
A concrete substructure cut of size `k`, together with a lower bound for
every legal cut, establishes the exact substructure connectivity.
-/
theorem substructureConnectivity_eq_of_cut
    {G : SimpleGraph V} {H : SimpleGraph W}
    (k : ℕ)
    (F : SubstructureFamily G H)
    (hF : F.IsCut)
    (hsize : F.size = k)
    (hlower : ∀ F' : SubstructureFamily G H, F'.IsCut → k ≤ F'.size) :
    substructureConnectivity G H = (k : ℕ∞) := by
  apply le_antisymm
  · simpa [hsize] using substructureConnectivity_le F hF
  · exact le_substructureConnectivity k hlower

end TopoProof
