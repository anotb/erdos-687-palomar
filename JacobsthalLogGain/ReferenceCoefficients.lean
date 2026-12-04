/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Explicit numerical estimates used with the three loss bounds in the
    quantitative Jacobsthal development. -/
namespace LogGain.SharperReference

theorem loss_two_lt :
    -(35:ℝ)/36-(Real.log 2)^2+3*Real.log 2 < 626785/1000000 := by
  have hl : (69314:ℝ)/100000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 < (69315:ℝ)/100000 := by linarith [Real.log_two_lt_d9]
  have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (69314:ℝ)/100000) hl.le 2
  linarith

theorem loss_three_lt :
    (623:ℝ)/432-(19:ℝ)/12*Real.log 2+(1:ℝ)/3*(Real.log 2)^2 < 504811/1000000 := by
  have hl : (69314:ℝ)/100000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 < (69315:ℝ)/100000 := by linarith [Real.log_two_lt_d9]
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hu.le 2
  linarith

/-- H₁₆ < log 30 gives exp γ < 30/16. -/
theorem exp_gamma_lt : Real.exp Real.eulerMascheroniConstant < 15/8 := by
  have h16 : Real.eulerMascheroniSeq' 16 = (harmonic 16 : ℝ) - Real.log 16 := by
    norm_num [Real.eulerMascheroniSeq']
  have hsum : (harmonic 16 : ℝ) < 339/100 := by norm_num
  have hlog30 : 339/100 < Real.log 30 := by
    rw [show (30:ℝ) = (2*3)*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hadd : Real.log (15/8 : ℝ) + Real.log 16 = Real.log 30 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 15/8)).mp
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 16
  linarith

end LogGain.SharperReference
