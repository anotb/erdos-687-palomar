-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalDrift

@[expose] public section

open Filter Set MeasureTheory Real

namespace Jacobsthal.Tilt

noncomputable section

def Hplus (state : ℝ) : ℝ := exp (-state)

def Hneg (state : ℝ) : ℝ := 1.02 * Drift.Hminus state

def factor (point : ℝ) : ℝ := (1 + 1 / point) ^ (0.04 : ℝ)

def kernel (point : ℝ) : ℝ := Drift.kernel point * factor point

theorem kernel_eq {point : ℝ} (positive : 0 < point) :
    kernel point = (1 + 1 / point) ^ (2.04 : ℝ) / point := by
  unfold kernel Drift.kernel factor
  rw [show (2.04 : ℝ) = (2 : ℕ) + 0.04 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_natCast, div_mul_eq_mul_div]

theorem factor_bound {point bound : ℝ} (positive : 0 < point) (nonneg : 0 ≤ bound)
    (estimate : 1 + 1 / point ≤ bound ^ 25) : factor point ≤ bound := by
  unfold factor
  refine (pow_le_pow_iff_left₀ (by positivity) nonneg (show 25 ≠ 0 by norm_num)).mp ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (0.04 : ℝ) * (25 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact estimate

theorem factor_at_two {point : ℝ} (above : 2 ≤ point) : factor point ≤ 1.017 := by
  apply factor_bound (by linarith) (by norm_num)
  exact (add_le_add_right (one_div_le_one_div_of_le (by norm_num) above) _).trans (by norm_num)

theorem factor_at_three {point : ℝ} (above : 3 ≤ point) : factor point ≤ 1.013 := by
  apply factor_bound (by linarith) (by norm_num)
  exact (add_le_add_right (one_div_le_one_div_of_le (by norm_num) above) _).trans (by norm_num)

theorem minus_pos (state : ℝ) : 0 < Drift.Hminus state := by
  have positive : 0 < max 3 (state - 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  simp only [Drift.Hminus]
  positivity

private theorem compare {base multiplier : ℝ} {original shifted : ℝ → ℝ}
    (finite : IntegrableOn original (Ioi base)) (measurable : Measurable shifted)
    (bounds : ∀ point ∈ Ioi base, 0 ≤ shifted point ∧ shifted point ≤ multiplier * original point) :
    IntegrableOn shifted (Ioi base) ∧
      (∫ point in Ioi base, shifted point) ≤ multiplier * ∫ point in Ioi base, original point := by
  have majorant : IntegrableOn (fun point => multiplier * original point) (Ioi base) :=
    Integrable.const_mul finite multiplier
  have shifted_finite : IntegrableOn shifted (Ioi base) := by
    refine Integrable.mono' majorant measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := base))] with point inside
    rw [Real.norm_eq_abs, abs_of_nonneg (bounds point inside).1]
    exact (bounds point inside).2
  refine ⟨shifted_finite, ?_⟩
  rw [← integral_const_mul]
  exact setIntegral_mono_on shifted_finite majorant measurableSet_Ioi fun point inside =>
    (bounds point inside).2

theorem odd_compare (state : ℝ) :
    IntegrableOn (fun point => kernel point * Hplus point) (Ioi (max 3 (state - 1))) ∧
    (∫ point in Ioi (max 3 (state - 1)), kernel point * Hplus point) ≤
      1.013 * ∫ point in Ioi (max 3 (state - 1)), Drift.inner point := by
  refine compare (Drift.inner_integrable (le_max_left _ _)) ?_ ?_
  · unfold kernel Drift.kernel factor Hplus
    fun_prop
  intro point inside
  have above := (le_max_left _ _).trans (mem_Ioi.mp inside).le
  have positive : 0 < point := by linarith
  have basic : 0 ≤ Drift.kernel point := by unfold Drift.kernel; positivity
  constructor
  · unfold kernel factor Hplus
    positivity
  · unfold kernel Hplus Drift.inner
    rw [mul_comm (Drift.kernel point), mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor_at_three above) (by positivity)

theorem even_compare {state : ℝ} (active : 3 ≤ state) :
    IntegrableOn (fun point => kernel point * Hneg point) (Ioi (state - 1)) ∧
    (∫ point in Ioi (state - 1), kernel point * Hneg point) ≤
      (1.017 * 1.02) * ∫ point in Ioi (state - 1), Drift.outer point := by
  refine compare (Drift.outer_integrable (by linarith)) ?_ ?_
  · unfold kernel Drift.kernel factor Hneg Drift.Hminus
    fun_prop
  intro point inside
  have above : 2 ≤ point := by linarith [mem_Ioi.mp inside]
  have positive : 0 < point := by linarith
  have basic : 0 ≤ Drift.kernel point := by unfold Drift.kernel; positivity
  have minus := minus_pos point
  constructor
  · unfold kernel factor Hneg
    positivity
  · unfold kernel Hneg Drift.outer
    calc
      _ = (factor point * 1.02) * (Drift.kernel point * Drift.Hminus point) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factor_at_two above) (by norm_num)) (by positivity)

theorem odd_bound (state : ℝ) :
    (∫ point in Ioi (max 3 (state - 1)), kernel point * Hplus point) < 0.999 * Hneg state := by
  refine lt_of_le_of_lt (odd_compare state).2 ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Drift.odd_bound state) (by norm_num)) ?_
  unfold Hneg
  linarith [minus_pos state]

theorem even_bound {state : ℝ} (active : 3 ≤ state) :
    (∫ point in Ioi (state - 1), kernel point * Hneg point) < 0.999 * Hplus state := by
  refine lt_of_le_of_lt (even_compare active).2 ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Drift.even_bound active) (by norm_num)) ?_
  unfold Hplus
  linarith [exp_pos (-state)]

end

end Jacobsthal.Tilt
