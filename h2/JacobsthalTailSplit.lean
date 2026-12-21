-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalOmegaMoment

@[expose] public section

open Finset

namespace Jacobsthal.Square

noncomputable def kept {Index : Type} (family : Finset Index) (size coeff : Index → ℝ)
    (bottom bound : ℝ) :=
  family.filter fun term ↦ bottom < size term ∧ coeff term ≠ 0 ∧ |coeff term| ≤ bound

theorem tail_split {Index : Type} (family : Finset Index) (size coeff read : Index → ℝ)
    {bottom bound budget : ℝ} {degree : ℕ} (pos : 0 < bound)
    (bounded : ∀ term ∈ family, |read term| ≤ 1)
    (small : (∑ term ∈ family with size term ≤ bottom, |coeff term|) ≤ budget)
    (heavy : (∑ term ∈ family, |coeff term| ^ (degree + 1)) ≤ budget * bound ^ degree) :
    (∑ term ∈ family, coeff term * read term) ≤
      (∑ term ∈ kept family size coeff bottom bound, coeff term * read term) + 2 * budget := by
  have power := pow_pos pos degree
  calc
    _ ≤ (∑ term ∈ kept family size coeff bottom bound, coeff term * read term) +
        (∑ term ∈ family with size term ≤ bottom, |coeff term|) +
        (∑ term ∈ family, |coeff term| ^ (degree + 1)) / bound ^ degree := by
      rw [kept, sum_filter, sum_filter, sum_div, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro term member
      have raw : coeff term * read term ≤ |coeff term| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (bounded term member)
      have nonnegative : 0 ≤ |coeff term| ^ (degree + 1) / bound ^ degree := by positivity
      by_cases low : size term ≤ bottom
      · have skip : ¬(bottom < size term ∧ coeff term ≠ 0 ∧ |coeff term| ≤ bound) :=
          fun retained ↦ low.not_gt retained.1
        rw [ite_eq_right skip, ite_eq_left low, zero_add]
        exact raw.trans (le_add_of_nonneg_right nonnegative)
      rw [ite_eq_right low, add_zero]
      by_cases retain : bottom < size term ∧ coeff term ≠ 0 ∧ |coeff term| ≤ bound
      · rw [ite_eq_left retain]
        exact le_add_of_nonneg_right nonnegative
      rw [ite_eq_right retain, zero_add]
      by_cases zero : coeff term = 0
      · exact (show coeff term * read term = 0 by rw [zero, zero_mul]).trans_le nonnegative
      have large : bound ≤ |coeff term| :=
        le_of_not_ge fun fits ↦ retain ⟨lt_of_not_ge low, zero, fits⟩
      refine raw.trans ((le_div_iff₀ power).mpr ?_)
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le large degree) (abs_nonneg _)
    _ ≤ _ := by linarith only [small, (div_le_iff₀ power).mpr heavy]

end Jacobsthal.Square
