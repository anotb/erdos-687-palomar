-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFirstLaw

@[expose] public section

open Real Filter
open scoped Topology

namespace Jacobsthal.Signed.Boundary

noncomputable def baseCut (width : ℕ) : ℝ :=
  log width / (1 + log (log width)) ^ (0.98 : ℝ)

theorem baseCut_small (cost : ℝ) : ∀ᶠ width : ℕ in atTop,
    baseCut width ≤ log width / 3 ∧
      cost * (baseCut width / log width) ^ (1.04 : ℝ) ≤ 1 / 2 := by
  have levels : Tendsto (fun width : ℕ => 1 + log (log width)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) loglog_budget_limit
  have grows := (tendsto_rpow_atTop (show (0 : ℝ) < 0.98 by norm_num)).comp levels
  have ratio : Tendsto (fun width : ℕ => baseCut width / log width) atTop (𝓝 0) := by
    refine grows.inv_tendsto_atTop.congr' ?_
    filter_upwards [log_budget_limit.eventually_gt_atTop 0] with width positive
    change ((1 + log (log width)) ^ (0.98 : ℝ))⁻¹ = baseCut width / log width
    rw [baseCut, div_right_comm, div_self positive.ne', one_div]
  have small := (ratio.rpow_const_nhds_zero (show (0 : ℝ) < 1.04 by norm_num)).const_mul cost
  rw [mul_zero] at small
  filter_upwards [log_budget_limit.eventually_gt_atTop 0,
    ratio.eventually_le_const (show (0 : ℝ) < 1 / 3 by norm_num),
    small.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with width positive bound error
  exact ⟨((div_le_iff₀ positive).mp bound).trans_eq (by ring), error⟩

theorem baseCut_grows : Tendsto baseCut atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ loglog_budget_limit
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, loglog_budget_limit.eventually_ge_atTop 1,
    loglog_square_small.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with width positive large small
  have level : 0 ≤ log (log width) := zero_le_one.trans large
  have power : (1 + log (log width)) ^ (0.98 : ℝ) ≤ 2 * log (log width) := by
    refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right level)
      (show (0.98 : ℝ) ≤ 1 by norm_num)).trans ?_
    rw [rpow_one]
    linarith
  rw [baseCut, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left power level).trans ?_
  linarith only [(div_le_iff₀ positive).mp small]

end Jacobsthal.Signed.Boundary
