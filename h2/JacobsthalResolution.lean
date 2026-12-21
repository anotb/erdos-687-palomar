-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalMertens

@[expose] public section

open Filter Real
open scoped Topology

namespace Jacobsthal.Mertens

def resolved (scale bottom : ℝ) : Prop :=
  allowance bottom * (1000 * (1 + scale / bottom)) ≤ 0.0005

theorem eventually_resolved {factor : ℝ} (pos : 0 < factor) :
    ∀ᶠ scale : ℝ in atTop, ∀ bottom : ℝ,
      factor * scale / (1 + log scale) ^ (0.98 : ℝ) ≤ bottom →
        16 ≤ bottom ∧ resolved scale bottom := by
  let rate := 2 / factor
  have ratePos : 0 < rate := by unfold rate; positivity
  have small : Tendsto (fun scale : ℝ => log scale ^ 2 / scale) atTop (𝓝 0) :=
    (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have linear := small.const_mul rate
  have total := (linear.add (small.const_mul (rate ^ 2))).const_mul ((8 * constant + 4) * 1000)
  simp only [mul_zero, add_zero] at linear total
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1,
    linear.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 16),
    total.eventually_le_const (by norm_num : (0 : ℝ) < 0.0005)] with scale scalePos high large tiny
  intro bottom lower
  have logPos : 0 < log scale := zero_lt_one.trans_le high
  have bottomPos : 0 < bottom := lt_of_lt_of_le (by positivity) lower
  have exponent : (1 + log scale) ^ (0.98 : ℝ) ≤ 2 * log scale := by
    refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right logPos.le)
      (by norm_num : (0.98 : ℝ) ≤ 1)).trans ?_
    rw [rpow_one]
    linarith
  have coarse : factor * scale ≤ bottom * (2 * log scale) :=
    ((div_le_iff₀ (by positivity)).mp lower).trans
      (mul_le_mul_of_nonneg_left exponent bottomPos.le)
  have ratio : scale / bottom ≤ rate * log scale := by
    unfold rate
    field_simp
    linarith only [coarse]
  have first : 1 / bottom ≤ rate * (log scale ^ 2 / scale) := by
    rw [← mul_div_assoc, div_le_div_iff₀ bottomPos scalePos, one_mul]
    exact ((div_le_iff₀ bottomPos).mp ratio).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith only [high]) ratePos.le) bottomPos.le)
  have second : 1 / bottom * (scale / bottom) ≤ rate ^ 2 * (log scale ^ 2 / scale) := by
    rw [← mul_div_assoc (rate ^ 2), le_div_iff₀ scalePos, ← mul_pow]
    exact (show 1 / bottom * (scale / bottom) * scale = (scale / bottom) ^ 2 by ring).le.trans
      (pow_le_pow_left₀ (by positivity) ratio 2)
  refine ⟨?_, ?_⟩
  · have bound := (div_le_div_iff₀ bottomPos (by norm_num : (0 : ℝ) < 16)).mp (first.trans large)
    linarith only [bound]
  · have nonnegative : 0 ≤ (8 * constant + 4) * 1000 := by linarith [constant_nonneg]
    unfold resolved allowance
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add first second) nonnegative).trans tiny)
    exact le_of_eq (by ring)

end Jacobsthal.Mertens
