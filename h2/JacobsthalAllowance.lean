-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBlockError
public import JacobsthalExpansion

@[expose] public section

open Filter Real
open scoped Topology

noncomputable section

namespace Jacobsthal.Page

def buffer (width : ℕ) := exp (log width ^ (0.05 : ℝ))

def fee (width : ℕ) := buffer width *
  (2 * flatError width * (exp (log width ^ (0.2 : ℝ)) + 1) +
    tailError width * (1 + log width ^ (0.2 : ℝ)))

theorem fee_nonneg (width : ℕ) : 0 ≤ fee width := by
  have level := rpow_nonneg (log_natCast_nonneg width) (0.2 : ℝ)
  unfold fee buffer flatError tailError
  positivity

theorem fee_bound (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (value : ℕ) :
    buffer width * (2 * flatError width + (value : ℝ)⁻¹ * tailError width) ≤
      fee width * (law data width residue).allowance (log width ^ (0.2 : ℝ)) value := by
  let level := log width ^ (0.2 : ℝ)
  let model := law data width residue
  have nonneg : 0 ≤ level := rpow_nonneg (log_natCast_nonneg width) _
  have mass := model.mass_nonneg value
  have count : (model.cutoff : ℝ) ≤ exp level := Nat.floor_le (exp_pos level).le
  have fixed : 1 ≤ (exp level + 1) * model.allowance level value := by
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < exp level + 1)]
    unfold Character.Law.allowance
    exact (one_div_le_one_div_of_le (by positivity : 0 < (model.cutoff : ℝ) + 1)
      (add_le_add count le_rfl)).trans (le_add_of_nonneg_left (add_nonneg mass (by positivity)))
  have variableCost : (value : ℝ)⁻¹ ≤ (1 + level) * model.allowance level value := by
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < 1 + level)]
    unfold Character.Law.allowance
    exact (le_add_of_nonneg_left mass).trans (le_add_of_nonneg_right (by positivity))
  rw [fee, mul_assoc (buffer width), add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (exp_pos _).le
  · rw [mul_assoc (2 * flatError width)]
    exact le_mul_of_one_le_right (by unfold flatError; positivity) fixed
  · rw [mul_assoc (tailError width), mul_comm (value : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left variableCost (exp_pos _).le

private theorem fee_small {width : ℕ} (large : 1 ≤ log width)
    (flat : 3 * log width ^ (0.2 : ℝ) ≤ log width ^ (0.3 : ℝ))
    (tail : 30 * log width ^ (0.05 : ℝ) ≤ log width ^ (0.06 : ℝ))
    (slow : log (log width) ≤ log width ^ (0.05 : ℝ)) :
    fee width ≤ 6 * exp (-(log width ^ (0.05 : ℝ))) := by
  have positive := zero_lt_one.trans_le large
  have level := rpow_nonneg positive.le (0.2 : ℝ)
  have compare := rpow_le_rpow_of_exponent_le large (by norm_num : (0.05 : ℝ) ≤ 0.2)
  have upper := rpow_le_rpow_of_exponent_le large (by norm_num : (0.2 : ℝ) ≤ 1)
  rw [rpow_one] at upper
  have first : exp (log width ^ (0.2 : ℝ)) + 1 ≤ 2 * exp (log width ^ (0.2 : ℝ)) := by
    linarith only [one_le_exp_iff.mpr level]
  have second : 1 + log width ^ (0.2 : ℝ) ≤ 2 * buffer width := by
    have bound : log width ≤ buffer width := (log_le_iff_le_exp positive).mp slow
    linarith only [upper, bound, large]
  have fixed : buffer width * (2 * flatError width * (exp (log width ^ (0.2 : ℝ)) + 1)) ≤
      4 * exp (-(log width ^ (0.05 : ℝ))) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left first
      (by unfold flatError; positivity : 0 ≤ 2 * flatError width)) (exp_pos _).le).trans ?_
    calc
      _ = 4 * exp (log width ^ (0.05 : ℝ) + -(log width ^ (0.3 : ℝ)) +
          log width ^ (0.2 : ℝ)) := by
        rw [exp_add, exp_add, flatError]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [flat, compare]))
        (by norm_num)
  have variableCost : buffer width * (tailError width * (1 + log width ^ (0.2 : ℝ))) ≤
      2 * exp (-(log width ^ (0.05 : ℝ))) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left second
      (show 0 ≤ tailError width from (exp_pos _).le)) (exp_pos _).le).trans ?_
    calc
      _ = 2 * exp (log width ^ (0.05 : ℝ) + -0.1 * log width ^ (0.06 : ℝ) +
          log width ^ (0.05 : ℝ)) := by
        rw [exp_add, exp_add, buffer, tailError]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [tail])) (by norm_num)
  rw [fee, mul_add]
  linarith only [fixed, variableCost]

theorem fee_limit : Tendsto fee atTop (𝓝 0) := by
  have grows (power : ℝ) (positive : 0 < power) :
      Tendsto (fun width : ℕ => log width ^ power) atTop atTop :=
    (tendsto_rpow_atTop positive).comp log_budget_limit
  have vanish := (tendsto_exp_neg_atTop_nhds_zero.comp (grows 0.05 (by norm_num))).const_mul
    (6 : ℝ)
  rw [mul_zero] at vanish
  refine squeeze_zero' (Eventually.of_forall fee_nonneg) ?_ vanish
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).tendsto_div_nhds_zero
  filter_upwards [log_budget_limit.eventually_ge_atTop 1,
    (grows 0.1 (by norm_num)).eventually_ge_atTop 3,
    (grows 0.01 (by norm_num)).eventually_ge_atTop 30,
    log_budget_limit.eventually (tiny.eventually_le_const zero_lt_one)]
    with width large flat tail slow
  have positive := zero_lt_one.trans_le large
  refine fee_small large ?_ ?_ ((div_le_one (rpow_pos_of_pos positive _)).mp slow)
  · refine (mul_le_mul_of_nonneg_right flat (rpow_nonneg positive.le _)).trans_eq ?_
    rw [← rpow_add positive, show (0.1 : ℝ) + 0.2 = 0.3 by norm_num]
  · refine (mul_le_mul_of_nonneg_right tail (rpow_nonneg positive.le _)).trans_eq ?_
    rw [← rpow_add positive, show (0.01 : ℝ) + 0.05 = 0.06 by norm_num]

end Jacobsthal.Page
