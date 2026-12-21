-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalTilt

@[expose] public section

open Real

namespace Jacobsthal.Tilt

variable {state height scale : ℝ}

theorem decay_cubic (large : 2 ≤ height) :
    height * (height ^ (1.04 : ℝ) * exp (-1.01 * height)) ≤ 6000000 * exp (-height) := by
  have positive : 0 < height := by linarith
  have exponent : height ^ (1.04 : ℝ) ≤ height ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have bound := Kernel.cubic_bound (point := 0.01 * height) (by positivity)
  unfold Kernel.cubic at bound
  have cube : height ^ 3 ≤ 6000000 * exp (0.01 * height) := by
    linarith only [bound, positive, sq_nonneg height]
  calc
    _ ≤ height * (height ^ 2 * exp (-1.01 * height)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right exponent (exp_pos _).le) positive.le
    _ = height ^ 3 * exp (-1.01 * height) := by ring
    _ ≤ 6000000 * exp (0.01 * height) * exp (-1.01 * height) :=
      mul_le_mul_of_nonneg_right cube (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add, show 0.01 * height + -1.01 * height = -height by ring]

theorem negative_weight_lower (active : 2 ≤ state) (inside : state ≤ height) :
    exp (-height) ≤ 6 * height * Hneg state := by
  let start := max 3 (state - 1)
  have start_pos : 0 < start := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have upper : start ≤ height + 1 := max_le (by linarith) (by linarith)
  have exponential : exp (-height) ≤ 3 * exp (-start) := by
    calc
      _ ≤ exp (1 + -start) := exp_le_exp.mpr (by linarith)
      _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (exp_pos _).le
  have weight : exp (-start) ≤ start * Hneg state := by
    change exp (-start) ≤ start * (1.02 * ((1 + 1 / start) * exp (-start) / start))
    field_simp
    nlinarith [exp_pos (-start)]
  have nonneg : 0 ≤ Hneg state := mul_nonneg (by norm_num) (minus_pos state).le
  refine exponential.trans ?_
  calc
    _ ≤ 3 * (start * Hneg state) := mul_le_mul_of_nonneg_left weight (by norm_num)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) nonneg

theorem decay_bounds (active : 2 ≤ state) (inside : state ≤ height) :
    height ^ (1.04 : ℝ) * exp (-1.01 * height) ≤ 36000000 * Hplus state ∧
    height ^ (1.04 : ℝ) * exp (-1.01 * height) ≤ 36000000 * Hneg state := by
  have positive : 0 < height := by linarith
  have cube := decay_cubic (active.trans inside)
  constructor
  · unfold Hplus
    have alone := le_mul_of_one_le_left (show 0 ≤ height ^ (1.04 : ℝ) * exp (-1.01 * height)
      by positivity) (show 1 ≤ height by linarith)
    exact (alone.trans cube).trans (mul_le_mul (by norm_num)
      (exp_le_exp.mpr (neg_le_neg inside)) (exp_pos _).le (by norm_num))
  · apply le_of_mul_le_mul_left _ positive
    linarith only [cube, negative_weight_lower active inside]

theorem decay_constant : ∃ constant : ℝ, 0 < constant ∧ ∀ state height : ℝ,
    2 ≤ state → state ≤ height →
    height ^ (1.04 : ℝ) * exp (-1.01 * height) ≤ constant * Hplus state ∧
    height ^ (1.04 : ℝ) * exp (-1.01 * height) ≤ constant * Hneg state :=
  ⟨36000000, by norm_num, fun _ _ active inside => decay_bounds active inside⟩

theorem decay_remainder (large : 2 ≤ height) (cutoff : height ≤ 1000 * log scale) :
    scale ^ (-1500 : ℝ) ≤ exp (-1.01 * height) := by
  refine (le_abs_self _).trans ((Real.abs_rpow_le_exp_log_mul _ _).trans ?_)
  exact exp_le_exp.mpr (by linarith)

end Jacobsthal.Tilt
