-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalKernel

@[expose] public section

open Filter Set MeasureTheory Real
open scoped Topology

namespace Jacobsthal.Drift

noncomputable section

def kernel (point : ℝ) : ℝ := (1 + 1 / point) ^ 2 / point

def Hminus (state : ℝ) : ℝ :=
  let start := max 3 (state - 1)
  (1 + 1 / start) * exp (-start) / start

def inner (point : ℝ) : ℝ := kernel point * exp (-point)

def outer (point : ℝ) : ℝ := kernel point * Hminus point

def density (point : ℝ) : ℝ := (1 + 1 / point) * exp (-point) / point

def innerPrimitive (point : ℝ) : ℝ := -(exp (-point) / point)

variable {base : ℝ}

theorem inner_derivative (lower : 3 ≤ base) (point : ℝ) (inside : point ∈ Ici base) :
    HasDerivAt innerPrimitive (density point) point := by
  have positive : 0 < point := by linarith [mem_Ici.mp inside]
  have numerator := (hasDerivAt_id' point).neg.exp
  unfold innerPrimitive density
  convert! (numerator.fun_div (hasDerivAt_id' point) positive.ne').neg using 1
  norm_num
  field_simp
  ring

theorem inner_limit : Tendsto innerPrimitive atTop (𝓝 0) := by
  have result := (tendsto_exp_neg_atTop_nhds_zero.div_atTop
    (tendsto_id : Tendsto (fun point : ℝ => point) atTop atTop)).neg
  rw [neg_zero] at result
  unfold innerPrimitive
  exact result

theorem density_nonneg (lower : 3 ≤ base) (point : ℝ) (inside : point ∈ Ioi base) :
    0 ≤ density point := by
  have positive : 0 < point := by linarith [mem_Ioi.mp inside]
  unfold density
  positivity

theorem inner_comparison (lower : 3 ≤ base) (point : ℝ) (inside : point ∈ Ioi base) :
    inner point ≤ (1 + 1 / base) * density point := by
  have positive : 0 < base := by linarith
  calc
    _ = (1 + 1 / point) * density point := by unfold inner kernel density; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add_right (one_div_le_one_div_of_le positive (mem_Ioi.mp inside).le) _)
      (density_nonneg lower point inside)

theorem inner_majorant (lower : 3 ≤ base) :
    IntegrableOn (fun point => (1 + 1 / base) * density point) (Ioi base) :=
  Integrable.const_mul (integrableOn_Ioi_deriv_of_nonneg' (inner_derivative lower)
    (density_nonneg lower) inner_limit) _

theorem inner_integrable (lower : 3 ≤ base) : IntegrableOn inner (Ioi base) := by
  have measurable : Measurable inner := by unfold inner kernel; fun_prop
  refine Integrable.mono' (inner_majorant lower) measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := base))] with point inside
  have positive : 0 < point := by linarith [mem_Ioi.mp inside]
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ inner point by unfold inner kernel; positivity)]
  exact inner_comparison lower point inside

theorem inner_bound (lower : 3 ≤ base) :
    (∫ point in Ioi base, inner point) ≤ (1 + 1 / base) * exp (-base) / base := by
  refine (setIntegral_mono_on (inner_integrable lower) (inner_majorant lower)
    measurableSet_Ioi (inner_comparison lower)).trans ?_
  rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg' (inner_derivative lower)
    (density_nonneg lower) inner_limit, innerPrimitive, zero_sub, neg_neg, mul_div_assoc]

theorem odd_bound (state : ℝ) :
    (∫ point in Ioi (max 3 (state - 1)), kernel point * exp (-point)) ≤ Hminus state :=
  inner_bound (le_max_left _ _)

theorem outer_far (lower : 4 ≤ base) :
    EqOn outer (fun point => exp (1 - base) * Kernel.tail base point) (Ioi base) := by
  intro point inside
  have large : 3 ≤ point - 1 := by linarith [mem_Ioi.mp inside]
  have positive : 0 < point := by linarith
  have shift : 0 < point - 1 := by linarith
  simp only [outer, kernel, Hminus, max_eq_right large, Kernel.tail]
  rw [← mul_assoc (exp (1 - base)), ← exp_add,
    show 1 - base + (base - point) = -(point - 1) by ring]
  field_simp
  ring

theorem far_integrable (lower : 4 ≤ base) : IntegrableOn outer (Ioi base) := by
  have scaled : IntegrableOn (fun point => exp (1 - base) * Kernel.tail base point) (Ioi base) :=
    Integrable.const_mul (Kernel.tail_integrable lower) _
  exact scaled.congr_fun (outer_far lower).symm measurableSet_Ioi

theorem far_integral (lower : 4 ≤ base) :
    (∫ point in Ioi base, outer point) = exp (1 - base) * ∫ point in Ioi base, Kernel.tail base point := by
  rw [setIntegral_congr_fun measurableSet_Ioi (outer_far lower), integral_const_mul]

def outerPrimitive (point : ℝ) : ℝ := log point - 2 / point - 1 / (2 * point ^ 2)

theorem outer_derivative {point : ℝ} (positive : 0 < point) :
    HasDerivAt outerPrimitive (kernel point) point := by
  have first := (hasDerivAt_const point (2 : ℝ)).fun_div (hasDerivAt_id' point) positive.ne'
  have second := (hasDerivAt_const point (1 : ℝ)).fun_div
    (((hasDerivAt_id' point).pow 2).const_mul 2) (by dsimp; positivity)
  unfold outerPrimitive kernel
  convert! ((Real.hasDerivAt_log positive.ne').fun_sub first).fun_sub second using 1
  norm_num
  field_simp
  ring

theorem kernel_integrable (lower : 2 ≤ base) (upper : base ≤ 4) :
    IntervalIntegrable kernel volume base 4 := by
  apply ContinuousOn.intervalIntegrable_of_Icc upper
  intro point inside
  have positive : 0 < point := by linarith [inside.1]
  apply ContinuousAt.continuousWithinAt
  unfold kernel
  fun_prop (disch := positivity)

theorem kernel_integral (lower : 2 ≤ base) (upper : base ≤ 4) :
    (∫ point in Ioc base 4, kernel point) =
      log (4 / base) + 2 / base - 1 / 2 + 1 / (2 * base ^ 2) - 1 / 32 := by
  have derivative : ∀ point ∈ uIcc base 4, HasDerivAt outerPrimitive (kernel point) point := by
    rw [uIcc_of_le upper]
    intro point inside
    exact outer_derivative (by linarith [inside.1])
  rw [← intervalIntegral.integral_of_le upper,
    intervalIntegral.integral_eq_sub_of_hasDerivAt derivative (kernel_integrable lower upper),
    outerPrimitive, outerPrimitive, Real.log_div (by norm_num) (by linarith)]
  ring

theorem outer_near (base : ℝ) :
    EqOn outer (fun point => exp (-3) * (4 / 9) * kernel point) (Ioc base 4) := by
  intro point inside
  have close : point - 1 ≤ 3 := by linarith [inside.2]
  simp only [outer, Hminus, max_eq_left close]
  ring

theorem near_integrable (lower : 2 ≤ base) (upper : base ≤ 4) :
    IntegrableOn outer (Ioc base 4) := by
  have finite := (intervalIntegrable_iff_integrableOn_Ioc_of_le upper).mp (kernel_integrable lower upper)
  have scaled : IntegrableOn (fun point => exp (-3) * (4 / 9) * kernel point) (Ioc base 4) :=
    Integrable.const_mul finite _
  exact scaled.congr_fun (outer_near base).symm measurableSet_Ioc

theorem split_domain (upper : base ≤ 4) : Ioc base 4 ∪ Ioi 4 = Ioi base := by
  rw [Ioc_union_Ioi (le_max_right _ _), min_eq_left upper]

theorem outer_integrable (lower : 2 ≤ base) : IntegrableOn outer (Ioi base) := by
  rcases le_total base 4 with upper | far
  · rw [← split_domain upper]
    exact (near_integrable lower upper).union (far_integrable le_rfl)
  · exact far_integrable far

theorem near_bound (lower : 2 ≤ base) (upper : base ≤ 4) :
    exp (base + 1) * (∫ point in Ioi base, outer point) < 0.95 := by
  rw [← split_domain upper, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (near_integrable lower upper) (far_integrable le_rfl),
    setIntegral_congr_fun measurableSet_Ioc (outer_near base), integral_const_mul,
    kernel_integral lower upper, far_integral le_rfl, show (1 : ℝ) - 4 = -3 by norm_num,
    mul_assoc (exp (-3)), ← mul_add, ← mul_assoc, ← exp_add,
    show base + 1 + -3 = base - 2 by ring]
  refine lt_of_le_of_lt ?_ (Kernel.middle_bound lower upper)
  exact mul_le_mul_of_nonneg_left (add_le_add_right Kernel.tail_numeric _) (exp_pos _).le

theorem normalized_bound (lower : 2 ≤ base) :
    exp (base + 1) * (∫ point in Ioi base, outer point) < 0.95 := by
  rcases le_total base 4 with upper | far
  · exact near_bound lower upper
  · rw [far_integral far, ← mul_assoc, ← exp_add, show base + 1 + (1 - base) = 2 by ring]
    exact Kernel.upper_branch far

theorem even_bound {state : ℝ} (active : 3 ≤ state) :
    (∫ point in Ioi (state - 1), kernel point * Hminus point) ≤ 0.95 * exp (-state) := by
  have normalized := normalized_bound (base := state - 1) (by linarith)
  rw [sub_add_cancel] at normalized
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos state)]
  exact normalized.le

end

end Jacobsthal.Drift
