-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Narrowed Mathlib imports for the Windows build.
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open Filter Set MeasureTheory Real
open scoped Topology

namespace Jacobsthal.Kernel

noncomputable section

def tail (base point : ℝ) : ℝ :=
  exp (base - point) * ((point + 1) ^ 2 / (point ^ 2 * (point - 1) ^ 2))

def envelope (base point : ℝ) : ℝ := exp (base - point) * ((point + 1) / (point - 1) ^ 3)

def primitive (base point : ℝ) : ℝ := -(exp (base - point) / (point - 1) ^ 2)

variable {base : ℝ}

theorem derivative (start : 4 ≤ base) (point : ℝ) (inside : point ∈ Ici base) :
    HasDerivAt (primitive base) (envelope base point) point := by
  have positive : 0 < point - 1 := by linarith [mem_Ici.mp inside]
  have numerator := ((hasDerivAt_id' point).const_sub base).exp
  have denominator := ((hasDerivAt_id' point).sub_const 1).pow 2
  unfold primitive envelope
  convert! (numerator.fun_div denominator (pow_ne_zero 2 positive.ne')).neg using 1
  norm_num
  field_simp
  ring

theorem primitive_limit (base : ℝ) : Tendsto (primitive base) atTop (𝓝 0) := by
  have down : Tendsto (fun point : ℝ => base - point) atTop atBot := by
    refine tendsto_atBot.mpr fun level => ?_
    filter_upwards [eventually_ge_atTop (base - level)] with point high
    linarith
  have up : Tendsto (fun point : ℝ => point - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun level => ?_
    filter_upwards [eventually_ge_atTop (level + 1)] with point high
    linarith
  have limit := (tendsto_exp_atBot.comp down).div_atTop
    ((tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).comp up)
  have result := limit.neg
  rw [neg_zero] at result
  unfold primitive
  exact result

theorem envelope_nonneg (start : 4 ≤ base) (point : ℝ) (inside : point ∈ Ioi base) :
    0 ≤ envelope base point := by
  have positive : 0 < point := by linarith [mem_Ioi.mp inside]
  have lower : 0 < point - 1 := by linarith [mem_Ioi.mp inside]
  unfold envelope
  positivity

theorem tail_le (start : 4 ≤ base) (point : ℝ) (inside : point ∈ Ioi base) :
    tail base point ≤ envelope base point := by
  have positive : 0 < point := by linarith [mem_Ioi.mp inside]
  have lower : 0 < point - 1 := by linarith [mem_Ioi.mp inside]
  unfold tail envelope
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  field_simp
  nlinarith

theorem tail_integrable (start : 4 ≤ base) : IntegrableOn (tail base) (Ioi base) := by
  have majorant := integrableOn_Ioi_deriv_of_nonneg' (derivative start)
    (envelope_nonneg start) (primitive_limit base)
  have measurable : Measurable (tail base) := by unfold tail; fun_prop
  refine Integrable.mono' majorant measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := base))] with point inside
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tail base point by unfold tail; positivity)]
  exact tail_le start point inside

theorem tail_bound (start : 4 ≤ base) :
    (∫ point in Ioi base, tail base point) ≤ 1 / (base - 1) ^ 2 := by
  have majorant := integrableOn_Ioi_deriv_of_nonneg' (derivative start)
    (envelope_nonneg start) (primitive_limit base)
  refine (setIntegral_mono_on (tail_integrable start) majorant measurableSet_Ioi (tail_le start)).trans ?_
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (derivative start) (envelope_nonneg start)
    (primitive_limit base)]
  simp [primitive]

theorem tail_numeric : (∫ point in Ioi (4 : ℝ), exp (4 - point) *
    ((point + 1) ^ 2 / (point ^ 2 * (point - 1) ^ 2))) ≤ 0.113 := by
  exact (tail_bound (le_refl 4)).trans (by norm_num)

theorem exp_two_bound : exp 2 ≤ 7.4 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add, ← sq]
  exact (pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 2).trans (by norm_num)

theorem log_bound {point : ℝ} (lower : 2 ≤ point) (upper : point ≤ 4) :
    log (4 / point) ≤ 2 / point - point / 8 := by
  have positive : 0 < point := by linarith
  have above : 1 ≤ 4 / point := (one_le_div positive).mpr upper
  have compare := Real.self_le_sinh_iff.mpr (log_nonneg above)
  rw [Real.sinh_eq, exp_neg, exp_log (by positivity)] at compare
  exact compare.trans_eq (by field_simp; ring)

def cubic (point : ℝ) : ℝ := 1 + point + point ^ 2 / 2 + point ^ 3 / 6

theorem cubic_bound {point : ℝ} (positive : 0 ≤ point) : cubic point ≤ exp point := by
  have estimate := Real.sum_le_exp_of_nonneg positive 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at estimate
  exact estimate

private theorem polynomial_bound {shift : ℝ} (lower : -1 / 2 ≤ shift) (upper : shift ≤ 3 / 2) :
    0 < 19 / 888 * shift ^ 5 - 95 / 1776 * shift ^ 4 - 1379 / 5328 * shift ^ 3 +
      848359 / 1332000 * shift ^ 2 - 29103 / 592000 * shift + 361307 / 10656000 := by
  have square : shift ^ 2 ≤ 9 / 4 := by nlinarith
  have third : -1 / 8 ≤ shift ^ 3 := by
    nlinarith only [mul_nonneg (show 0 ≤ shift + 1 / 2 by linarith)
      (show 0 ≤ shift ^ 2 - shift / 2 + 1 / 4 by nlinarith [sq_nonneg (shift - 1 / 4)])]
  have factor : 1 / 10 ≤ 19 / 888 * shift ^ 3 - 95 / 1776 * shift ^ 2 -
      1379 / 5328 * shift + 848359 / 1332000 := by linarith
  have remainder : 0 < 1 / 10 * shift ^ 2 - 29103 / 592000 * shift + 361307 / 10656000 := by
    nlinarith only [sq_nonneg (shift - 29103 / 118400)]
  linarith only [mul_le_mul_of_nonneg_right factor (sq_nonneg shift), remainder]

theorem rational_bound {point : ℝ} (lower : 2 ≤ point) (upper : point ≤ 4) :
    4 / 9 * (2 / point - point / 8 + 2 / point - 1 / 2 + 1 / (2 * point ^ 2) - 1 / 32) + 0.113 <
      19 / 148 * cubic (4 - point) := by
  have positive : 0 < point := by linarith
  have estimate := polynomial_bound (shift := 7 / 2 - point) (by linarith) (by linarith)
  unfold cubic
  field_simp
  linarith only [estimate]

def middle (point : ℝ) : ℝ :=
  exp (point - 2) * (4 / 9 * (log (4 / point) + 2 / point - 1 / 2 +
    1 / (2 * point ^ 2) - 1 / 32) + 0.113)

theorem middle_bound {point : ℝ} (lower : 2 ≤ point) (upper : point ≤ 4) : middle point < 0.95 := by
  have cubic_le := cubic_bound (sub_nonneg.mpr upper)
  have product : exp (4 - point) ≤ 7.4 * exp (2 - point) := by
    rw [show 4 - point = 2 + (2 - point) by ring, exp_add]
    exact mul_le_mul_of_nonneg_right exp_two_bound (exp_pos _).le
  unfold middle
  apply (lt_div_iff₀' (exp_pos (point - 2))).mp
  rw [div_eq_mul_inv 0.95, ← exp_neg, neg_sub]
  linarith only [cubic_le.trans product, log_bound lower upper, rational_bound lower upper]

theorem upper_branch (start : 4 ≤ base) :
    exp 2 * (∫ point in Ioi base, tail base point) < 0.95 := by
  have floor : (3 : ℝ) ^ 2 ≤ (base - 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have small := (tail_bound start).trans (one_div_le_one_div_of_le (by norm_num) floor)
  exact ((mul_le_mul_of_nonneg_left small (exp_pos 2).le).trans
    (mul_le_mul_of_nonneg_right exp_two_bound (by norm_num))).trans_lt (by norm_num)

theorem strict_contraction : (2 : ℝ) ^ (0.04 : ℝ) * 0.95 < 1 := by
  have logarithm := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have upper := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 0.04 by norm_num)
    (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have small : exp (log 2 * 0.04) ≤ exp 0.04 := exp_le_exp.mpr (by linarith)
  linarith

end

end Jacobsthal.Kernel
