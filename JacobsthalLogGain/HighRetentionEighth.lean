/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.FixedCore
public import JacobsthalLogGain.ReferenceEighth

@[expose] public section

namespace LogGain.Source
open Filter

/-- The survivor count with retained coefficient `0.1251`, from the reference margin
    `0.1252 < -1/100 + 2I/M_g`. -/
theorem eighth_core_pointwise : ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    ((1251:ℝ)/10000) * Real.log (Real.log z) * ((lengthAt z : ℝ)/(Real.log z)^2)
      ≤ ((LogGain.survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ) := by
  have h := core_at_retention (A := 1252/10000) (s := 9999/10000) (t := 1/1000000)
    (by norm_num) LogGain.EighthReference.reference_margin_eighth
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with z hz hl
  intro a
  apply le_trans _ (hz a)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right (by norm_num) (Real.log_pos hl).le

end LogGain.Source
