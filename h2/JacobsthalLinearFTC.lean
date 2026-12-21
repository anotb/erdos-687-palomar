-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLinear

@[expose] public section

open Real AnalyticNumberTheory.SieveMethods

namespace Jacobsthal.Signed.Boundary.Linear

private theorem profile_difference (upper : Bool) {first last : ℝ}
    (active : (if upper then (1 : ℝ) else 2) ≤ first) (order : first ≤ last) :
    profile upper last - profile upper first =
      ∫ state in first..last, scaled (!upper) (state - 1) := by
  have low : 1 ≤ first := le_trans (by cases upper <;> norm_num) active
  simp only [profile, max_eq_right low, max_eq_right (low.trans order), scaled]
  rw [intervalIntegral.integral_const_mul, linearSieveProfile_integral_from upper active order]
  ring

private theorem active_lipschitz (upper : Bool) {first last : ℝ}
    (active : (if upper then (1 : ℝ) else 2) ≤ first) (order : first ≤ last) :
    |profile upper last - profile upper first| ≤ 2 * (last - first) := by
  rw [profile_difference upper active order, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 : ℝ)) ?_).trans_eq ?_
  · intro state _
    obtain ⟨positive, bound⟩ := scaled_bounds (!upper) (state - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg positive]
    exact bound
  · rw [abs_of_nonneg (sub_nonneg.mpr order)]

theorem profile_lipschitz (upper : Bool) {first last : ℝ} (low : 1 ≤ first) (order : first ≤ last) :
    |profile upper last - profile upper first| ≤ 2 * (last - first) := by
  cases upper with
  | true => exact active_lipschitz true low order
  | false =>
    rcases le_total 2 first with active | short
    · exact active_lipschitz false active order
    rw [flatNeg first short]
    rcases le_total last 2 with early | late
    · rw [flatNeg last early, sub_zero, abs_zero]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr order)
    have bound := active_lipschitz false (first := 2) le_rfl late
    rw [flatNeg 2 le_rfl] at bound
    exact bound.trans (by linarith only [short])

theorem derivative (upper : Bool) (height top : ℝ) (big : 16 ≤ height)
    (positive : 0 < top) (ordered : top ≤ height) (odd : upper = false → 2 * top ≤ height)
    (point : ℝ) (inside : point ∈ Set.Icc height (height + 1)) :
    HasDerivWithinAt (fun input => polarity upper * (profile upper (input / top) / input))
      (-(2 * balance upper (point / top) / point ^ 2)) (Set.Icc height (height + 1)) point := by
  have active : (if upper then (1 : ℝ) else 2) ≤ height / top := by
    cases upper with
    | true => exact (one_le_div positive).mpr ordered
    | false => exact (le_div_iff₀ positive).mpr (odd rfl)
  have continuous : Continuous (fun state : ℝ => scaled (!upper) (state - 1)) :=
    (continuous_scaled (!upper)).comp (continuous_id.sub continuous_const)
  have slope : HasDerivWithinAt (fun input : ℝ => profile upper (input / top))
      (scaled (!upper) (point / top - 1) * (1 / top)) (Set.Icc height (height + 1)) point := by
    have primitive := (continuous.integral_hasStrictDerivAt (height / top) (point / top)).hasDerivAt
    have composite := (primitive.const_add (profile upper (height / top))).comp_of_eq point
      ((hasDerivAt_id' point).div_const top) rfl
    refine composite.hasDerivWithinAt.congr_of_mem ?_ inside
    intro input member
    change profile upper (input / top) = profile upper (height / top) +
      ∫ state in (height / top)..(input / top), scaled (!upper) (state - 1)
    rw [← profile_difference upper active (div_le_div_of_nonneg_right member.1 positive.le)]
    ring
  have nonzero : point ≠ 0 := by linarith only [big, inside.1]
  have quotient := slope.fun_div (hasDerivAt_id' point).hasDerivWithinAt nonzero
  refine (quotient.const_mul (polarity upper)).congr_deriv ?_
  unfold balance
  ring

end Jacobsthal.Signed.Boundary.Linear
