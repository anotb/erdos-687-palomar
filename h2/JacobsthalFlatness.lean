-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRange

@[expose] public section

open Real Filter

namespace Jacobsthal.Signed.Node

def flatMesh (width : ℕ) (bottom : ℝ) : Prop :=
  1000 * (1 + log width / bottom) / bottom ≤ exp (-1.01 * (log width / bottom))

private theorem flat_ratio {factor level : ℝ} (positive : 0 < factor) (large : 1 ≤ level)
    (power : 8 / factor ≤ level ^ (0.02 : ℝ)) :
    (1 + level) ^ (0.98 : ℝ) ≤ factor * level / 4 := by
  have pos : 0 < 1 + level := by linarith
  have bound : (1 + level) ^ (0.98 : ℝ) * 8 / factor ≤ 2 * level := by
    calc
      _ = (1 + level) ^ (0.98 : ℝ) * (8 / factor) := mul_div_assoc _ _ _
      _ ≤ (1 + level) ^ (0.98 : ℝ) * (1 + level) ^ (0.02 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact power.trans (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      _ = 1 + level := by
        rw [← Real.rpow_add pos, show (0.98 : ℝ) + 0.02 = 1 by norm_num, Real.rpow_one]
      _ ≤ 2 * level := by linarith
  linarith only [(div_le_iff₀ positive).mp bound]

private theorem flat_bound {scale bottom : ℝ} (scalePos : 0 < scale) (bottomPos : 0 < bottom)
    (large : 1 ≤ log scale) (ratio : scale / bottom ≤ log scale / 4)
    (small : (log scale) ^ 2 / exp (1 / 2 * log scale) ≤ 1 / 2000) :
    1000 * (1 + scale / bottom) / bottom ≤ exp (-1.01 * (scale / bottom)) := by
  have prod : (1 + scale / bottom) * (scale / bottom) ≤ (2 * log scale) * log scale :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  calc
    _ = (1000 * (1 + scale / bottom) * (scale / bottom)) / scale := by field_simp
    _ ≤ exp (1 / 2 * log scale) / scale := by
      apply div_le_div_of_nonneg_right _ scalePos.le
      linarith only [prod, (div_le_iff₀ (exp_pos _)).mp small]
    _ = exp (1 / 2 * log scale - log scale) := by rw [exp_sub, exp_log scalePos]
    _ ≤ exp (-1.01 * (scale / bottom)) := exp_le_exp.mpr (by linarith)

theorem eventually_flat {factor : ℝ} (positive : 0 < factor) :
    ∀ᶠ width : ℕ in atTop, ∀ bottom : ℝ,
      factor * log width / (1 + log (log width)) ^ (0.98 : ℝ) ≤ bottom →
      flatMesh width bottom := by
  have grows : Tendsto (fun width : ℕ => log width) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have levels : Tendsto (fun width : ℕ => log (log width)) atTop atTop :=
    Real.tendsto_log_atTop.comp grows
  have powers := tendsto_rpow_atTop (show (0 : ℝ) < 0.02 by norm_num)
  have small := (isLittleO_pow_exp_pos_mul_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    levels.eventually (eventually_ge_atTop 1),
    levels.eventually (powers.eventually (eventually_ge_atTop (8 / factor))),
    levels.eventually (small.eventually_le_const (show (0 : ℝ) < 1 / 2000 by norm_num))]
    with width scalePos large power approx
  intro bottom lower
  have pos : 0 < 1 + log (log width) := by linarith
  have bottomPos : 0 < bottom := lt_of_lt_of_le (by positivity) lower
  refine flat_bound scalePos bottomPos large ?_ approx
  apply (div_le_iff₀ bottomPos).mpr
  apply (mul_le_mul_iff_right₀ positive).mp
  calc
    _ ≤ bottom * (1 + log (log width)) ^ (0.98 : ℝ) := (div_le_iff₀ (by positivity)).mp lower
    _ ≤ bottom * (factor * log (log width) / 4) :=
      mul_le_mul_of_nonneg_left (flat_ratio positive large power) bottomPos.le
    _ = factor * (log (log width) / 4 * bottom) := by ring

end Jacobsthal.Signed.Node
