/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.FixedCore
public import JacobsthalLogGain.SharperReference

@[expose] public section

namespace LogGain.Source
open Filter

theorem sharp_core_pointwise : ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    ((339:ℝ)/10000) * Real.log (Real.log z) * ((lengthAt z : ℝ)/(Real.log z)^2)
      ≤ ((LogGain.survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ) := by
  have h := core_at_retention (A := 34/1000) (s := 999/1000) (t := 1/100000)
    (by norm_num) LogGain.SharperReference.reference_margin
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with z hz hl
  intro a
  apply le_trans _ (hz a)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right (by norm_num) (Real.log_pos hl).le

end LogGain.Source
