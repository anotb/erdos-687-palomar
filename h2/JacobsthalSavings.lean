-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCosts

@[expose] public section

open Filter Real
open scoped Topology

namespace Jacobsthal

theorem Obstruction.center_power_gap (seq : Obstruction) (power : ℝ) :
    ∀ᶠ index in atTop, (power + 1) * log (log (seq.width index)) ≤
      seq.centerExponent index - log (seq.budget index) := by
  filter_upwards [seq.savings_limit.eventually_ge_atTop (2 * (power + 1)),
    seq.loglog_comparison, seq.width_ge] with index large compare larger
  have paid := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ compare.1 compare.2.1 2)
    (speed_pos index).le
  have enough := large.trans (mul_le_mul_of_nonneg_left compare.2.1 (speed_pos index).le)
  have covers := mul_le_mul_of_nonneg_right enough (compare.1.trans compare.2.1)
  have below : lengthScale (speed index) (seq.budget index) ≤ (seq.width index : ℝ) := Nat.le_ceil _
  rw [scale_exponential (seq.budget_pos index)] at below
  have positive : 0 < (seq.width index : ℝ) := by exact_mod_cast (seq.budget_pos index).trans_le larger
  have lower := exp_le_exp.mp (below.trans_eq (exp_log positive).symm)
  unfold Obstruction.centerExponent
  linarith

theorem Obstruction.center_saving (seq : Obstruction) {center : ℕ → ℕ}
    (enough : ∀ᶠ index in atTop, exp (seq.centerExponent index) / 2 ≤ (center index : ℝ))
    (power : ℕ) : Tendsto (fun index ↦ ((seq.primes index).card : ℝ) / center index *
      (log (seq.width index)) ^ power) atTop (𝓝 0) := by
  have small := (tendsto_exp_neg_atTop_nhds_zero.comp
    (loglog_budget_limit.comp seq.width_limit)).const_mul (2 : ℝ)
  rw [mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
  · filter_upwards [seq.log_width_limit.eventually_gt_atTop 0] with index positive
    positivity
  filter_upwards [enough, seq.center_power_gap power, seq.log_width_limit.eventually_gt_atTop 0]
    with index threshold gap positive
  have budget_pos : 0 < (seq.budget index : ℝ) := by exact_mod_cast seq.budget_pos index
  have ratio := div_le_div₀ budget_pos.le (by exact_mod_cast seq.size index :
    ((seq.primes index).card : ℝ) ≤ seq.budget index) (by positivity) threshold
  refine (mul_le_mul_of_nonneg_right ratio (pow_nonneg positive.le power)).trans ?_
  change _ ≤ 2 * exp (-log (log (seq.width index)))
  calc
    _ = 2 * exp (log (seq.budget index) - seq.centerExponent index +
        (power : ℝ) * log (log (seq.width index))) := by
      rw [exp_add, exp_sub, exp_log budget_pos, exp_nat_mul, exp_log positive]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem Target.superlog (bound : Target) (power : ℝ) :
    Tendsto (fun budget : ℕ ↦ (jacobsthal budget : ℝ) * (log budget) ^ power / (budget : ℝ)^2)
      atTop (𝓝 0) := by
  obtain ⟨rate, constant, rate_pos, constant_pos, uniform⟩ := bound
  have small := (tendsto_exp_neg_atTop_nhds_zero.comp loglog_budget_limit).const_mul constant
  rw [mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
  · filter_upwards [log_budget_limit.eventually_gt_atTop 0] with budget positive
    positivity
  filter_upwards [uniform, (loglog_budget_limit.const_mul_atTop rate_pos).eventually_ge_atTop
    (power + 1), log_budget_limit.eventually_gt_atTop 1, eventually_ge_atTop 1]
      with budget estimate enough high positive
  have log_pos := zero_lt_one.trans high
  have paid := mul_le_mul_of_nonneg_right enough (log_nonneg high.le)
  have budget_pos : 0 < (budget : ℝ) := by exact_mod_cast positive
  change _ ≤ constant * exp (-log (log budget))
  calc
    _ ≤ constant * lengthScale rate budget * (log budget) ^ power / (budget : ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right estimate (by positivity)) (sq_nonneg _)
    _ = constant * exp (-rate * log (log budget) ^ 2 + log (log budget) * power) := by
      rw [lengthScale, rpow_def_of_pos log_pos, exp_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) constant_pos.le

end Jacobsthal
