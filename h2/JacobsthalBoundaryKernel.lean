-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Narrowed Mathlib imports for the Windows build.
module

public import Mathlib.NumberTheory.Chebyshev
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

open MeasureTheory Set Real Filter
open scoped Topology

noncomputable section

namespace Jacobsthal.BoundaryKernel

def profile (point : ℝ) : ℝ := exp (point - 2) * (log 3 - log point + 1 / point)

def bracket (point : ℝ) : ℝ := log 3 - log point - 1 / point ^ 2

theorem log_at_anchor : (0.149 : ℝ) ≤ log 3 - log 2.58 ∧ log 3 - log 2.58 ≤ 0.152 := by
  rw [← Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2.58 : ℝ) ≠ 0)]
  constructor
  · apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    refine (Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.149) (by norm_num) (n := 4) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.152) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]

theorem profile_at_anchor : profile 2.58 ≤ 0.967 := by
  have upper : exp (2.58 - 2) ≤ 1.79 := by
    refine (Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 2.58 - 2) (by norm_num) (n := 5) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  unfold profile
  refine (mul_le_mul upper (add_le_add log_at_anchor.2 le_rfl) (by linarith [log_at_anchor.1]) (by norm_num)).trans ?_
  norm_num

theorem bracket_at_anchor : -0.002 ≤ bracket 2.58 ∧ bracket 2.58 ≤ 0.002 := by
  unfold bracket
  constructor <;> linarith [log_at_anchor.1, log_at_anchor.2]

theorem bracket_decreases {first second : ℝ} (lower : 2 ≤ first) (ordered : first ≤ second) :
    bracket second ≤ bracket first := by
  have firstPos : 0 < first := by linarith
  have secondPos : 0 < second := by linarith
  have logs := Real.log_le_sub_one_of_pos (div_pos firstPos secondPos)
  rw [Real.log_div firstPos.ne' secondPos.ne'] at logs
  have rational : first / second - 1 + 1 / first ^ 2 - 1 / second ^ 2 ≤ 0 := by
    have large : 0 ≤ second * first ^ 2 - second - first := by
      nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ first ^ 2 by nlinarith) secondPos.le]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr ordered) large]
  unfold bracket
  linarith

theorem profile_derivative {point : ℝ} (positive : 0 < point) :
    HasDerivAt profile (exp (point - 2) * bracket point) point := by
  have exponential := ((hasDerivAt_id' point).sub_const 2).exp
  have logarithm := ((hasDerivAt_id' point).log positive.ne').const_sub (log 3)
  have reciprocal := (hasDerivAt_const point (1 : ℝ)).div (hasDerivAt_id' point) positive.ne'
  convert exponential.mul (logarithm.add reciprocal) using 1
  · rfl
  unfold bracket
  simp only [Pi.add_apply, Pi.div_apply]
  ring

theorem profile_slope {first second : ℝ} (lower : 2 ≤ first) (ordered : first < second) :
    ∃ point ∈ Ioo first second, exp (point - 2) * bracket point =
      (profile second - profile first) / (second - first) := by
  refine exists_hasDerivAt_eq_slope profile (fun point => exp (point - 2) * bracket point) ordered ?_ ?_
  · intro point member
    exact (profile_derivative (by linarith [member.1] : 0 < point)).continuousAt.continuousWithinAt
  · exact fun point member => profile_derivative (by linarith [member.1])

theorem middle {point : ℝ} (lower : 2 ≤ point) (upper : point ≤ 3) : profile point ≤ 0.98 := by
  rcases lt_trichotomy point 2.58 with left | anchor | right
  · obtain ⟨sample, inside, slope⟩ := profile_slope lower left
    have bound : -0.002 ≤ bracket sample := bracket_at_anchor.1.trans
      (bracket_decreases (lower.trans inside.1.le) inside.2.le)
    have factor : exp (sample - 2) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith [inside.2] : sample - 2 ≤ 1)).trans Real.exp_one_lt_three.le
    have derivative : -0.006 ≤ exp (sample - 2) * bracket sample := by
      nlinarith [mul_le_mul_of_nonneg_left bound (exp_pos (sample - 2)).le]
    rw [slope, le_div_iff₀ (by linarith : 0 < 2.58 - point)] at derivative
    linarith [profile_at_anchor]
  · rw [anchor]
    linarith [profile_at_anchor]
  · obtain ⟨sample, inside, slope⟩ := profile_slope (by norm_num) right
    have bound : bracket sample ≤ 0.002 :=
      (bracket_decreases (by norm_num) inside.1.le).trans bracket_at_anchor.2
    have factor : exp (sample - 2) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith [inside.2] : sample - 2 ≤ 1)).trans Real.exp_one_lt_three.le
    have derivative : exp (sample - 2) * bracket sample ≤ 0.006 := by
      nlinarith [mul_le_mul_of_nonneg_left bound (exp_pos (sample - 2)).le]
    rw [slope, div_le_iff₀ (by linarith : 0 < point - 2.58)] at derivative
    linarith [profile_at_anchor]

def kernel (rate point : ℝ) : ℝ := (point + 1) / point ^ 2 * exp (-(rate * max point 3))

def tailPrimitive (point : ℝ) : ℝ := -(exp (-point) / point)

def frontPrimitive (point : ℝ) : ℝ := (log point - 1 / point) * exp (-3)

theorem nonnegative (rate : ℝ) {point : ℝ} (positive : 0 < point) : 0 ≤ kernel rate point := by
  unfold kernel
  positivity

theorem tail_derivative {point : ℝ} (lower : 3 ≤ point) :
    HasDerivAt tailPrimitive (kernel 1 point) point := by
  have positive : 0 < point := by linarith
  have derivative := (((hasDerivAt_id' point).neg.exp).div (hasDerivAt_id' point) positive.ne').neg
  convert derivative using 1
  · rfl
  rw [kernel, max_eq_left lower, one_mul]
  simp only [Pi.neg_apply]
  ring

theorem tail_limit : Tendsto tailPrimitive atTop (𝓝 0) := by
  unfold tailPrimitive
  simpa only [id_eq, neg_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.div_atTop tendsto_id).neg

theorem tail_integrable {start : ℝ} (lower : 3 ≤ start) : IntegrableOn (kernel 1) (Ioi start) := by
  refine integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tail_limit
  · exact fun _ member => tail_derivative (lower.trans (mem_Ici.mp member))
  · exact fun _ member => nonnegative _ (by linarith [mem_Ioi.mp member])

theorem integral_tail {start : ℝ} (lower : 3 ≤ start) :
    (∫ point in Ioi start, kernel 1 point) = exp (-start) / start := by
  have derivative : ∀ point ∈ Ici start, HasDerivAt tailPrimitive (kernel 1 point) point :=
    fun _ member => tail_derivative (lower.trans (mem_Ici.mp member))
  have positive : ∀ point ∈ Ioi start, 0 ≤ kernel 1 point :=
    fun _ member => nonnegative _ (by linarith [mem_Ioi.mp member])
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' derivative positive tail_limit, tailPrimitive, zero_sub, neg_neg]

theorem front_derivative {point : ℝ} (positive : 0 < point) (upper : point ≤ 3) :
    HasDerivAt frontPrimitive (kernel 1 point) point := by
  have reciprocal := (hasDerivAt_const point (1 : ℝ)).div (hasDerivAt_id' point) positive.ne'
  have derivative := (((hasDerivAt_id' point).log positive.ne').sub reciprocal).mul_const (exp (-3))
  convert derivative using 1
  · rfl
  rw [kernel, max_eq_right upper, one_mul]
  field_simp
  ring

theorem front_integrable {start : ℝ} (lower : 2 ≤ start) (upper : start ≤ 3) :
    IntervalIntegrable (kernel 1) volume start 3 := by
  apply ContinuousOn.intervalIntegrable_of_Icc upper
  intro point member
  have positive : 0 < point := by linarith [member.1]
  refine ContinuousAt.continuousWithinAt ?_
  unfold kernel
  fun_prop (disch := positivity)

theorem integral_front {start : ℝ} (lower : 2 ≤ start) (upper : start ≤ 3) :
    (∫ point in Ioc start 3, kernel 1 point) = frontPrimitive 3 - frontPrimitive start := by
  rw [← intervalIntegral.integral_of_le upper]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (front_integrable lower upper)
  rw [uIcc_of_le upper]
  exact fun _ member => front_derivative (by linarith [member.1]) member.2

theorem integrable {start : ℝ} (lower : 2 ≤ start) : IntegrableOn (kernel 1) (Ioi start) := by
  rcases le_total 3 start with tail | front
  · exact tail_integrable tail
  · rw [← Ioc_union_Ioi_eq_Ioi front]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le front).mp
      (front_integrable lower front)).union (tail_integrable le_rfl)

theorem integral_middle {start : ℝ} (lower : 2 ≤ start) (upper : start ≤ 3) :
    (∫ point in Ioi start, kernel 1 point) = profile start * exp (-(start + 1)) := by
  have front := (intervalIntegrable_iff_integrableOn_Ioc_of_le upper).mp (front_integrable lower upper)
  rw [← Ioc_union_Ioi_eq_Ioi upper, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    front (tail_integrable le_rfl), integral_front lower upper, integral_tail le_rfl]
  unfold frontPrimitive profile
  rw [mul_right_comm (exp (start - 2)), ← Real.exp_add, show start - 2 + -(start + 1) = -3 by ring]
  ring

theorem base_bound {start : ℝ} (lower : 2 ≤ start) :
    (∫ point in Ioi start, kernel 1 point) ≤ 0.98 * exp (-(start + 1)) := by
  rcases le_total start 3 with front | tail
  · rw [integral_middle lower front]
    exact mul_le_mul_of_nonneg_right (middle lower front) (exp_pos _).le
  · have small : exp 1 / start ≤ 0.98 := by
      apply (div_le_iff₀ (by linarith : 0 < start)).mpr
      linarith [Real.exp_one_lt_d9]
    rw [integral_tail tail]
    calc
      _ = exp 1 / start * exp (-(start + 1)) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add, show 1 + -(start + 1) = -start by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right small (exp_pos _).le

theorem comparison {start point : ℝ} (lower : 2 ≤ start) (member : point ∈ Ioi start) :
    kernel 1.01 point ≤ exp (-(0.01 * start)) * kernel 1 point := by
  have larger := mem_Ioi.mp member
  unfold kernel
  rw [mul_left_comm (exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg (by linarith) (sq_nonneg _))
  linarith [le_max_left point (3 : ℝ)]

theorem integrable_stronger {start : ℝ} (lower : 2 ≤ start) :
    IntegrableOn (kernel 1.01) (Ioi start) := by
  have majorant : Integrable (fun point => exp (-(0.01 * start)) * kernel 1 point)
      (volume.restrict (Ioi start)) := Integrable.const_mul (integrable lower) _
  refine majorant.mono' ?_ ?_
  · unfold kernel
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := start))] with point member
    rw [Real.norm_eq_abs, abs_of_nonneg (nonnegative _ (by linarith [mem_Ioi.mp member] : 0 < point))]
    exact comparison lower member

theorem stronger_bound {start : ℝ} (lower : 2 ≤ start) :
    (∫ point in Ioi start, kernel 1.01 point) ≤ 0.995 * exp (-(1.01 * (start + 1))) := by
  have majorant : IntegrableOn (fun point => exp (-(0.01 * start)) * kernel 1 point) (Ioi start) :=
    Integrable.const_mul (integrable lower) _
  have numeric : 0.98 * exp 0.01 ≤ 0.995 := by
    have upper := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 0.01) (by norm_num)
    linarith
  refine (setIntegral_mono_on (integrable_stronger lower) majorant measurableSet_Ioi
    (fun _ member => comparison lower member)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (base_bound lower) (exp_pos _).le).trans ?_
  calc
    _ = (0.98 * exp 0.01) * exp (-(1.01 * (start + 1))) := by
      rw [mul_left_comm (exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right numeric (exp_pos _).le

theorem shifted (scale : ℝ) : max 2 (scale - 1) + 1 = max scale 3 := by
  rcases le_total scale 3 with small | large
  · rw [max_eq_right small, max_eq_left (by linarith : scale - 1 ≤ 2)]
    norm_num
  · rw [max_eq_left large, max_eq_right (by linarith : 2 ≤ scale - 1)]
    ring

theorem boundary_base (scale : ℝ) :
    (∫ point in Ioi (max 2 (scale - 1)), (point + 1) / point ^ 2 * exp (-(max point 3))) ≤
      0.98 * exp (-(max scale 3)) := by
  simpa only [kernel, one_mul, shifted] using base_bound (le_max_left 2 (scale - 1))

theorem boundary_stronger (scale : ℝ) :
    (∫ point in Ioi (max 2 (scale - 1)), (point + 1) / point ^ 2 * exp (-1.01 * max point 3)) ≤
      0.995 * exp (-1.01 * max scale 3) := by
  simpa only [kernel, neg_mul, shifted] using stronger_bound (le_max_left 2 (scale - 1))

end Jacobsthal.BoundaryKernel
