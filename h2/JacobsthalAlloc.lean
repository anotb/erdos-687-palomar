-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalSignalPaths
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

open Finset
open scoped Classical

namespace Jacobsthal.Cartesian

noncomputable def arrangements {Index : Type} [Fintype Index] [DecidableEq Index]
    (allowed : Index → Finset ℕ) :=
  (Fintype.piFinset allowed).filter Function.Injective

theorem mem_arrangements {Index : Type} [Fintype Index] [DecidableEq Index]
    {allowed : Index → Finset ℕ} {tuple : Index → ℕ} :
    tuple ∈ arrangements allowed ↔
      (∀ index, tuple index ∈ allowed index) ∧ Function.Injective tuple := by
  rw [arrangements, mem_filter, Fintype.mem_piFinset]

theorem allocate {Index : Type} [Fintype Index] [DecidableEq Index]
    {allowed : Index → Finset ℕ} (ample : ∀ index, Fintype.card Index ≤ (allowed index).card) :
    (arrangements allowed).Nonempty := by
  have hall (indices : Finset Index) : indices.card ≤ (indices.biUnion allowed).card := by
    rcases indices.eq_empty_or_nonempty with empty | ⟨index, member⟩
    · simp [empty]
    calc
      indices.card ≤ (univ : Finset Index).card := card_le_card (subset_univ _)
      _ = Fintype.card Index := card_univ
      _ ≤ (allowed index).card := ample index
      _ ≤ _ := card_le_card (subset_biUnion_of_mem allowed member)
  obtain ⟨tuple, injective, fits⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  exact ⟨tuple, mem_arrangements.mpr ⟨fits, injective⟩⟩

end Jacobsthal.Cartesian
