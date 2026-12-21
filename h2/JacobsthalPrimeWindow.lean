-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPageProfile

@[expose] public section

open Real Filter

noncomputable section

namespace Jacobsthal.Page

def cap (width : ℕ) := (width : ℝ) * exp (4 * log width ^ (0.04 : ℝ))

def floorPoint (width : ℕ) := (width : ℝ) * exp (-(log width ^ (0.35 : ℝ)))

private theorem plate_cap {width : ℕ} (large : 1 ≤ log width) {data : EndData}
    (shape : data.Parameters width) (side : Bool) {value : ℕ} (positive : 0 < value) :
    data.plateRight width side value ≤ cap width := by
  let level := log width ^ (0.04 : ℝ)
  have high : 1 ≤ level := one_le_rpow large (by norm_num)
  have twice : 2 ≤ exp (level + level) := by
    linarith only [high, add_one_le_exp (level + level)]
  have scale : (data.denominator : ℝ) * width ≤ (width : ℝ) * exp level :=
    (mul_le_mul_of_nonneg_right shape.height (Nat.cast_nonneg width)).trans_eq (mul_comm _ _)
  have first : (data.denominator : ℝ) * width ≤ (width : ℝ) * exp (level + level) :=
    scale.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [high]))
      (Nat.cast_nonneg width))
  have second : |(data.numerator : ℝ)| ≤ (width : ℝ) * exp (level + level) := by
    rw [exp_add, ← mul_assoc]
    exact shape.intercept.trans (mul_le_mul_of_nonneg_right scale (exp_pos _).le)
  have total : (data.denominator : ℝ) * width + |(data.numerator : ℝ)| ≤ cap width := by
    calc
      _ ≤ (width : ℝ) * exp (level + level) + width * exp (level + level) :=
        add_le_add first second
      _ = (width : ℝ) * (2 * exp (level + level)) := by ring
      _ ≤ (width : ℝ) * (exp (level + level) * exp (level + level)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right twice (exp_pos _).le)
          (Nat.cast_nonneg width)
      _ = (width : ℝ) * exp (4 * level) := by
        rw [← exp_add, show level + level + (level + level) = 4 * level by ring]
  have one : 1 ≤ (value : ℝ) := by exact_mod_cast (show 1 ≤ value from positive)
  have bound := total.trans (le_mul_of_one_le_right (by unfold cap; positivity) one)
  have realPos := zero_lt_one.trans_le one
  cases side with
  | false =>
    change (data.numerator : ℝ) / value ≤ cap width
    have nonneg : 0 ≤ (data.denominator : ℝ) * width := by positivity
    exact (div_le_iff₀ realPos).mpr ((le_abs_self _).trans
      ((le_add_of_nonneg_left nonneg).trans bound))
  | true =>
    change ((data.denominator : ℝ) * width - data.numerator) / value ≤ cap width
    rw [div_le_iff₀ realPos, sub_eq_add_neg]
    exact (add_le_add le_rfl (neg_le_abs _)).trans bound

theorem window_bounds : ∀ᶠ width : ℕ in atTop,
    exp 1 ≤ (width : ℝ) ∧ exp (90 / 100 * log width) ≤ floorPoint width ∧
    floorPoint width ≤ width ∧ (width : ℝ) ≤ cap width ∧
    ∀ data : EndData, data.Parameters width → ∀ (side : Bool) (value : ℕ),
      0 < value → data.plateRight width side value ≤ cap width := by
  have grows : Tendsto (fun width : ℕ => log width ^ (0.65 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.65)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_ge_atTop 1, grows.eventually_ge_atTop 10,
    eventually_gt_atTop 0] with width large enough positive
  have widthPos : 0 < (width : ℝ) := Nat.cast_pos.mpr positive
  have logPos := zero_lt_one.trans_le large
  have small : 10 * log width ^ (0.35 : ℝ) ≤ log width := by
    calc
      _ ≤ log width ^ (0.65 : ℝ) * log width ^ (0.35 : ℝ) :=
        mul_le_mul_of_nonneg_right enough (rpow_nonneg logPos.le _)
      _ = log width := by
        rw [← rpow_add logPos, show (0.65 : ℝ) + 0.35 = 1 by norm_num, rpow_one]
  refine ⟨(le_log_iff_exp_le widthPos).mp large, ?_, ?_, ?_,
    fun _ shape side _ valid => plate_cap large shape side valid⟩
  · calc
      _ ≤ exp (log width + -(log width ^ (0.35 : ℝ))) :=
        exp_le_exp.mpr (by linarith only [small])
      _ = floorPoint width := by rw [floorPoint, exp_add, exp_log widthPos]
  · exact mul_le_of_le_one_right widthPos.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_nonneg logPos.le _)))
  · exact le_mul_of_one_le_right widthPos.le
      (one_le_exp_iff.mpr (mul_nonneg (by norm_num) (rpow_nonneg logPos.le _)))

theorem window_region {speed : ℝ} (pos : 0 < speed) :
    ∀ᶠ width : ℕ in atTop, limitAt width ≤ exp (speed * √(log (cap width))) := by
  have grows : Tendsto (fun width : ℕ => log width ^ (0.1 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).comp log_budget_limit
  filter_upwards [window_bounds, log_budget_limit.eventually_ge_atTop 1,
    grows.eventually_ge_atTop (1 / speed)] with width bounds large enough
  have logPos := zero_lt_one.trans_le large
  have widthPos := (exp_pos 1).trans_le bounds.1
  have factor : 1 ≤ speed * log width ^ (0.1 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ pos).mp enough
  have fit : log width ^ (0.4 : ℝ) ≤ speed * √(log (cap width)) := by
    calc
      _ ≤ speed * log width ^ (0.1 : ℝ) * log width ^ (0.4 : ℝ) :=
        le_mul_of_one_le_left (rpow_nonneg logPos.le _) factor
      _ = speed * √(log width) := by
        rw [mul_assoc, ← rpow_add logPos, sqrt_eq_rpow,
          show (0.1 : ℝ) + 0.4 = 1 / 2 by norm_num]
      _ ≤ speed * √(log (cap width)) :=
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt (log_le_log widthPos bounds.2.2.2.1)) pos.le
  have high : 1 ≤ log width ^ (0.4 : ℝ) := one_le_rpow large (by norm_num)
  exact max_le (by linarith only [high, fit, add_one_le_exp (speed * √(log (cap width)))])
    (exp_le_exp.mpr fit)

end Jacobsthal.Page
