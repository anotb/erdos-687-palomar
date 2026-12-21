-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSignalPaths

@[expose] public section

open Finset

namespace Jacobsthal.Cartesian

theorem recolor {Index : Type} [Fintype Index] {allowed : Index → Finset ℕ}
    (coherent : ∀ first second, allowed first = allowed second ∨ Disjoint (allowed first) (allowed second))
    {left right : Index → ℕ} (leftIn : ∀ index, left index ∈ allowed index)
    (rightIn : ∀ index, right index ∈ allowed index)
    (leftInj : Function.Injective left) (rightInj : Function.Injective right) :
    ∃ perm : Equiv.Perm ℕ, (∀ index value, perm value ∈ allowed index ↔ value ∈ allowed index) ∧
      ∀ index, perm (left index) = right index := by
  classical
  have extend (indices : Finset Index) :
      ∃ perm : Equiv.Perm ℕ, (∀ index value, perm value ∈ allowed index ↔ value ∈ allowed index) ∧
        ∀ index ∈ indices, perm (left index) = right index := by
    induction indices using Finset.induction_on with
    | empty => exact ⟨Equiv.refl ℕ, fun _ _ ↦ Iff.rfl, by simp⟩
    | @insert fresh rest outside previous =>
      obtain ⟨perm, preserves, paired⟩ := previous
      have source := (preserves fresh _).mpr (leftIn fresh)
      have target := rightIn fresh
      have same (index : Index) : perm (left fresh) ∈ allowed index ↔ right fresh ∈ allowed index := by
        rcases coherent fresh index with equal | separate
        · rw [← equal]
          exact iff_of_true source target
        · exact iff_of_false (disjoint_left.mp separate source) (disjoint_left.mp separate target)
      refine ⟨perm.trans (Equiv.swap (perm (left fresh)) (right fresh)), ?_, ?_⟩
      · intro index value
        rw [Equiv.trans_apply]
        refine Iff.trans ?_ (preserves index value)
        by_cases first : perm value = perm (left fresh)
        · rw [first, Equiv.swap_apply_left]
          exact (same index).symm
        by_cases second : perm value = right fresh
        · rw [second, Equiv.swap_apply_right]
          exact same index
        rw [Equiv.swap_apply_of_ne_of_ne first second]
      · intro index member
        rw [Equiv.trans_apply]
        rcases mem_insert.mp member with rfl | present
        · exact Equiv.swap_apply_left _ _
        have distinct : index ≠ fresh := fun equal ↦ outside (equal ▸ present)
        have first : perm (left index) ≠ perm (left fresh) :=
          fun equal ↦ distinct (leftInj (perm.injective equal))
        have second : perm (left index) ≠ right fresh := by
          rw [paired index present]
          exact fun equal ↦ distinct (rightInj equal)
        rw [Equiv.swap_apply_of_ne_of_ne first second, paired index present]
  obtain ⟨perm, preserves, paired⟩ := extend univ
  exact ⟨perm, preserves, fun index ↦ paired index (mem_univ _)⟩

end Jacobsthal.Cartesian
