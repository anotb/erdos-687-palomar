-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalStamp

@[expose] public section

open Real Finset

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary

private theorem field_count {ell : ℝ} (large : 10 ^ 24 ≤ ell) :
    ((6 + depth ell + 2 * depth ell * samples ell : ℕ) : ℝ) ≤ exp (0.014 * ell) := by
  have pos : 0 ≤ ell := by linarith
  have slots : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by positivity)
  have picks : (samples ell : ℝ) ≤ exp (0.01 * ell) := Nat.floor_le (exp_pos _).le
  have overhead : 6 + 3 * (depth ell : ℝ) ≤ exp (0.004 * ell) := by
    have growth := Real.pow_div_factorial_le_exp (0.004 * ell) (by positivity) 2
    norm_num [Nat.factorial] at growth
    nlinarith only [growth, slots, large, mul_le_mul_of_nonneg_right large pos]
  have scale : 1 ≤ exp (0.01 * ell) := one_le_exp_iff.mpr (by positivity)
  push_cast
  calc
    _ ≤ (6 + 3 * (depth ell : ℝ)) * exp (0.01 * ell) := by
      have fixed := le_mul_of_one_le_right (by positivity : 0 ≤ 6 + (depth ell : ℝ)) scale
      have variableCost := mul_le_mul_of_nonneg_left picks (by positivity : 0 ≤ 2 * (depth ell : ℝ))
      linarith only [fixed, variableCost]
    _ ≤ exp (0.004 * ell) * exp (0.01 * ell) :=
      mul_le_mul_of_nonneg_right overhead (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem field_cost {root : ℕ} (positive : 0 < log root)
    (large : 10 ^ 24 ≤ log (log root)) :
    log ((expFloor (targetHeight root) : ℝ) + 1) ≤ exp (0.011 * log (log root)) := by
  have height : targetHeight root = exp (0.01 * log (log root)) := by
    rw [targetHeight, rpow_def_of_pos positive, mul_comm]
  have scale : 1 ≤ targetHeight root := by
    rw [height, one_le_exp_iff]
    linarith
  have rounded : (expFloor (targetHeight root) : ℝ) ≤ exp (targetHeight root) :=
    Nat.floor_le (exp_pos _).le
  have factor : 2 ≤ exp (0.001 * log (log root)) := by
    linarith only [large, add_one_le_exp (0.001 * log (log root))]
  calc
    _ ≤ targetHeight root + 1 := by
      rw [log_le_iff_le_exp (by positivity), exp_add]
      linarith only [rounded, one_le_exp_iff.mpr (zero_le_one.trans scale),
        mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos (targetHeight root)).le]
    _ ≤ targetHeight root * 2 := by linarith only [scale]
    _ ≤ targetHeight root * exp (0.001 * log (log root)) :=
      mul_le_mul_of_nonneg_left factor (zero_le_one.trans scale)
    _ = _ := by rw [height, ← exp_add]; congr 1; ring

theorem book_cost {root : ℕ} (positive : 0 < log root) (large : 10 ^ 24 ≤ log (log root)) :
    log (book (log (log root)) (expFloor (targetHeight root))).card ≤
      exp (0.025 * log (log root)) := by
  rw [book_card, Nat.cast_pow, Nat.cast_add (expFloor (targetHeight root)) 1,
    Nat.cast_one, log_pow]
  refine (mul_le_mul (field_count large) (field_cost positive large)
    (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end Jacobsthal.Cartesian
