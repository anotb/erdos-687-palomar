-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPrimeWindow
public import JacobsthalExplicit

@[expose] public section

open Filter Real

namespace Jacobsthal.Page

private theorem power_budget (factor : ℝ) {lower upper : ℝ} (gap : lower < upper) :
    ∀ᶠ width : ℕ in atTop, factor * log width ^ lower ≤ log width ^ upper := by
  have grows : Tendsto (fun width : ℕ => log width ^ (upper - lower)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr gap)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, grows.eventually_ge_atTop factor]
    with width positive enough
  refine (mul_le_mul_of_nonneg_right enough (rpow_nonneg positive.le lower)).trans_eq ?_
  rw [← rpow_add positive, sub_add_cancel]

theorem analytic_decay {speed constant : ℝ} (speedPos : 0 < speed) (pos : 0 < constant) :
    ∀ᶠ width : ℕ in atTop,
      4 * exp (log width ^ (0.16 : ℝ)) * (constant * remainder speed (cap width)) ≤
        (width : ℝ) * exp (-(log width ^ (0.3 : ℝ))) := by
  filter_upwards [window_region (show 0 < speed / 7 by positivity),
    log_budget_limit.eventually_ge_atTop 1,
    power_budget (log (4 * constant)) (by norm_num : (0 : ℝ) < 0.4)]
    with width region large fixed
  rw [rpow_zero, mul_one] at fixed
  have cost : log width ^ (0.4 : ℝ) ≤ speed / 7 * √(log (cap width)) :=
    exp_le_exp.mp ((le_max_right (2 : ℝ) _).trans region)
  have small := rpow_le_rpow_of_exponent_le large (by norm_num : (0.04 : ℝ) ≤ 0.4)
  have count := rpow_le_rpow_of_exponent_le large (by norm_num : (0.16 : ℝ) ≤ 0.4)
  have target := rpow_le_rpow_of_exponent_le large (by norm_num : (0.3 : ℝ) ≤ 0.4)
  calc
    _ = (width : ℝ) * exp (log (4 * constant) + log width ^ (0.16 : ℝ) +
        4 * log width ^ (0.04 : ℝ) + -speed * √(log (cap width))) := by
      rw [exp_add, exp_add, exp_add, exp_log (by positivity : 0 < 4 * constant), remainder]
      unfold cap
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [cost, fixed, small, count, target])) (Nat.cast_nonneg width)

theorem scalar_decay : ∀ᶠ width : ℕ in atTop,
    4 * exp (log width ^ (0.04 : ℝ)) * exp (-0.2 * log width ^ (0.06 : ℝ)) ≤
      exp (-0.1 * log width ^ (0.06 : ℝ)) := by
  filter_upwards [power_budget (log 4) (by norm_num : (0 : ℝ) < 0.04),
    power_budget 20 (by norm_num : (0.04 : ℝ) < 0.06)] with width fixed small
  rw [rpow_zero, mul_one] at fixed
  calc
    _ = exp (log 4 + log width ^ (0.04 : ℝ) + -0.2 * log width ^ (0.06 : ℝ)) := by
      rw [exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 4)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [fixed, small])

theorem floor_decay : ∀ᶠ width : ℕ in atTop,
    (log width + 2) * (floorPoint width + 1) ≤
      (width : ℝ) * exp (-(log width ^ (0.3 : ℝ))) := by
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.3)).tendsto_div_nhds_zero
  filter_upwards [window_bounds, log_budget_limit.eventually_ge_atTop 4,
    log_budget_limit.eventually (tiny.eventually_le_const zero_lt_one),
    power_budget 3 (by norm_num : (0.3 : ℝ) < 0.35)] with width bounds high slow saving
  have positive : 0 < log width := by linarith only [high]
  have bottom : 1 ≤ floorPoint width :=
    (one_le_exp_iff.mpr (by linarith only [high] : 0 ≤ 90 / 100 * log width)).trans bounds.2.1
  have cost : log (log width) ≤ log width ^ (0.3 : ℝ) :=
    (div_le_one (rpow_pos_of_pos positive _)).mp slow
  have fixed := log_le_log (by norm_num : (0 : ℝ) < 4) high
  calc
    _ ≤ (2 * log width) * (2 * floorPoint width) :=
      mul_le_mul (by linarith only [high]) (by linarith only [bottom])
        (by linarith only [bottom]) (by positivity)
    _ = (width : ℝ) * exp (log 4 + log (log width) + -(log width ^ (0.35 : ℝ))) := by
      rw [exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 4), exp_log positive, floorPoint]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [fixed, cost, saving])) (Nat.cast_nonneg width)

end Jacobsthal.Page
