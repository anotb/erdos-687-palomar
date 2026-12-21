-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalComponent
public import JacobsthalGridScale

@[expose] public section

open Real

namespace Jacobsthal.Grid

private theorem component_budget {degree step length : ℕ} {scale cap : ℝ}
    (scaleOne : 1 ≤ scale) (capOne : 1 ≤ cap) (sizes : (degree : ℝ) ≤ cap)
    (steps : (step : ℝ) ≤ scale) (rows : (length : ℝ) ≤ scale ^ 2) :
    (errorBudget degree step length : ℝ) ≤ 31 * scale ^ 2 * cap ^ 2 := by
  have capNonneg : 0 ≤ cap := zero_le_one.trans capOne
  have first : (degree : ℝ) + 1 ≤ 2 * cap := by linarith only [sizes, capOne]
  have second : 2 * (step : ℝ) + 1 ≤ 3 * scale := by linarith only [steps, scaleOne]
  have tail : (degree : ℝ) ≤ scale ^ 2 * cap ^ 2 := by
    calc
      _ ≤ cap := sizes
      _ ≤ (1 : ℝ) ^ 2 * cap ^ 2 := by
        rw [one_pow, one_mul, sq]
        exact le_mul_of_one_le_right capNonneg capOne
      _ ≤ scale ^ 2 * cap ^ 2 := by gcongr
  unfold errorBudget
  push_cast
  calc
    _ ≤ 2 * cap * (3 * (scale ^ 2 * (2 * cap))) +
        (3 * scale) ^ 2 * (2 * cap ^ 2) + scale ^ 2 * cap ^ 2 := by
      exact add_le_add (add_le_add (mul_le_mul first (by gcongr) (by positivity) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ (by positivity) second 2) (by gcongr)
          (by positivity) (by positivity))) tail
    _ = 31 * scale ^ 2 * cap ^ 2 := by ring

theorem error_budget {root count : ℕ} (high : 1 ≤ log root)
    (steps : (stepAt root : ℝ) ≤ exp (0.35 * log root))
    (rows : (rowsAt root : ℝ) ≤ exp (0.7 * log root))
    (sizes : (limitAt root : ℝ) ≤ exp (0.01 * log root))
    (few : (count : ℝ) ≤ exp (0.01 * log root)) :
    ((count * (2 * limitAt root * errorBudget (limitAt root) (stepAt root) (rowsAt root)) : ℕ) : ℝ) ≤
      100 * exp (0.75 * log root) := by
  have rowBound : (rowsAt root : ℝ) ≤ exp (0.35 * log root) ^ 2 := by
    rw [sq, ← exp_add, show 0.35 * log root + 0.35 * log root = 0.7 * log root by ring]
    exact rows
  have cost := component_budget (one_le_exp_iff.mpr (by linarith only [high]))
    (one_le_exp_iff.mpr (by linarith only [high])) sizes steps rowBound
  push_cast
  calc
    _ ≤ exp (0.01 * log root) * (2 * exp (0.01 * log root) *
        (31 * exp (0.35 * log root) ^ 2 * exp (0.01 * log root) ^ 2)) := by
      exact mul_le_mul few (mul_le_mul (by gcongr) cost (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = 62 * (exp (0.35 * log root) ^ 2 * exp (0.01 * log root) ^ 4) := by ring
    _ = 62 * exp (0.74 * log root) := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      congr 2
      push_cast
      ring
    _ ≤ 100 * exp (0.75 * log root) := by
      exact mul_le_mul (by norm_num) (exp_le_exp.mpr (by linarith only [high]))
        (exp_pos _).le (by norm_num)

end Jacobsthal.Grid
