-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCommonPaths

@[expose] public section

open Real Filter

namespace Jacobsthal.Signed.Boundary

theorem access_scale {coeff eta : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3)
    (tiny : 0 < eta) :
    ∀ᶠ root : ℕ in atTop, 1 ≤ targetHeight root ∧ 16 ≤ coeff * targetHeight root ∧
      targetHeight root < log root ^ (0.1 : ℝ) ∧
      ∀ width : ℕ, log root ^ (0.1 : ℝ) ≤ log width →
        relativeCut coeff (targetHeight root) width ≤ eta * log width := by
  obtain ⟨threshold, small⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.98)).eventually_le_const tiny)
  filter_upwards [targetHeight_grows.eventually_ge_atTop 1,
    targetHeight_grows.eventually_ge_atTop (16 / coeff), log_budget_limit.eventually_gt_atTop 1,
    loglog_budget_limit.eventually_ge_atTop (threshold / 0.09)] with root large enough high tall
  have height := zero_lt_one.trans high
  have base := zero_lt_one.trans_le large
  have gap : targetHeight root < log root ^ (0.1 : ℝ) :=
    rpow_lt_rpow_of_exponent_lt high (by norm_num : (0.01 : ℝ) < 0.1)
  refine ⟨large, ((div_le_iff₀ pos).mp enough).trans_eq (mul_comm _ _), gap, ?_⟩
  intro width wide
  have widthPos := (base.trans gap).trans_le wide
  have argument : threshold ≤ 1 + log (log width / targetHeight root) := by
    have level := log_le_log (rpow_pos_of_pos height _) wide
    rw [log_rpow height] at level
    rw [log_div widthPos.ne' base.ne', targetHeight, log_rpow height]
    linarith only [level, (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.09)).mp tall]
  unfold relativeCut
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (small _ argument) pos.le).trans
      (mul_le_of_le_one_left tiny.le (by linarith only [third]))) widthPos.le

theorem access_wide {property : ℕ → Prop} (eventual : ∀ᶠ width in atTop, property width) :
    ∀ᶠ root : ℕ in atTop, ∀ width : ℕ, log root ^ (0.1 : ℝ) ≤ log width → property width := by
  obtain ⟨minimum, bound⟩ := eventually_atTop.mp eventual
  have grows : Tendsto (fun root : ℕ => log root ^ (0.1 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).comp log_budget_limit
  filter_upwards [grows.eventually_gt_atTop (minimum : ℝ)] with root high width wide
  have lower := high.trans_le wide
  have positive := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp
    ((Nat.cast_nonneg minimum).trans_lt lower))
  exact bound width (Nat.cast_le.mp (lower.le.trans
    ((log_le_sub_one_of_pos positive).trans (sub_le_self _ zero_le_one))))

end Jacobsthal.Signed.Boundary
