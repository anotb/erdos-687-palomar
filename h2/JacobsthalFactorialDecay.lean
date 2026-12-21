-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRho

@[expose] public section

open Real

namespace Jacobsthal.Signed.Boundary.Linear

theorem factorial_decay : ∃ constant : ℝ, 1 ≤ constant ∧
    ∀ state : ℝ, 2 ≤ state → ∃ count : ℕ, (count : ℝ) + 2 ≤ state ∧
      1 / (count.factorial : ℝ) ≤ constant * Real.exp (-2 * state) := by
  refine ⟨exp (exp 2 + 6), one_le_exp_iff.mpr (by positivity), ?_⟩
  intro state high
  let count := ⌊state - 2⌋₊
  have lower : (count : ℝ) ≤ state - 2 := Nat.floor_le (sub_nonneg.mpr high)
  have upper : state - 2 < (count : ℝ) + 1 := Nat.lt_floor_add_one _
  have bound := Real.pow_div_factorial_le_exp (exp 2) (exp_pos _).le count
  rw [← exp_nat_mul] at bound
  refine ⟨count, by linarith only [lower], ?_⟩
  calc
    _ = exp ((count : ℝ) * 2) / (count.factorial : ℝ) * exp (-((count : ℝ) * 2)) := by
      rw [div_mul_eq_mul_div, ← exp_add, add_neg_cancel, exp_zero]
    _ ≤ exp (exp 2) * exp (-((count : ℝ) * 2)) :=
      mul_le_mul_of_nonneg_right bound (exp_pos _).le
    _ ≤ exp (exp 2 + 6) * exp (-2 * state) := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [upper]

end Jacobsthal.Signed.Boundary.Linear
