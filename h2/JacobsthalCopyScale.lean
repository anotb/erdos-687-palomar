-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRecord

@[expose] public section

open Finset Real

namespace Jacobsthal.Cartesian

open Denominator

theorem copies_long {ell : ℝ} (large : 10 ^ 24 ≤ ell) :
    (exp (gain ell / 20) ^ 20) ^ 200 ≤ (samples ell : ℝ) ^ depth ell := by
  have pos : 0 < ell := by linarith
  have slots : ell / 450 ≤ (depth ell : ℝ) := by
    unfold depth
    linarith only [large, Nat.lt_floor_add_one (ell / 400)]
  obtain ⟨positive, lower, _⟩ := expFloor_bounds (show 0 ≤ 0.01 * ell by positivity)
  have picks : exp (0.009 * ell) ≤ (samples ell : ℝ) := by
    unfold samples
    exact (le_log_iff_exp_le (Nat.cast_pos.mpr positive)).mp (by linarith only [large, lower])
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le picks (depth ell))
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, exp_le_exp]
  push_cast
  unfold gain
  linarith only [mul_le_mul_of_nonneg_right slots pos.le]

theorem copies_short {ell : ℝ} {start : ℕ} (large : 10 ^ 24 ≤ ell)
    (high : ell ^ 2 ≤ log start) : (samples ell : ℝ) ^ depth ell ≤ start := by
  have pos : 0 < ell := by linarith
  have startPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg start)).mp
    ((sq_pos_of_pos pos).trans_le high))
  have slots : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by positivity)
  have picks : (samples ell : ℝ) ≤ exp (0.01 * ell) := Nat.floor_le (exp_pos _).le
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) picks (depth ell)).trans ?_
  rw [← exp_nat_mul, ← le_log_iff_exp_le startPos]
  linarith only [high, sq_nonneg ell, mul_le_mul_of_nonneg_right slots pos.le]

theorem replace_small {ell : ℝ} {start prime : ℕ} (large : 10 ^ 24 ≤ ell)
    (high : ell ^ 2 ≤ log start) (low : start < prime) :
    exp (gain ell / 20) / prime ≤ 1 / (2 * exp (gain ell / 20) ^ 24) := by
  have pos : 0 < ell := by linarith
  have startPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg start)).mp
    ((sq_pos_of_pos pos).trans_le high))
  have larger : (start : ℝ) < prime := by exact_mod_cast low
  have enough : 2 ≤ ell ^ 2 := by nlinarith only [large]
  rw [div_le_div_iff₀ (startPos.trans larger) (by positivity), one_mul, mul_left_comm,
    ← exp_nat_mul, ← exp_add]
  refine le_trans (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le) (le_trans ?_ larger.le)
  rw [← exp_add, ← le_log_iff_exp_le startPos]
  push_cast
  unfold gain
  linarith only [enough, high]

end Jacobsthal.Cartesian
