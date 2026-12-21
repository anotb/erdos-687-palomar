-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalNormalize
public import JacobsthalAbsorb
public import JacobsthalBuffer
public import JacobsthalPageTarget

@[expose] public section

open Real Filter Finset
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Page

def cost (width : ℕ) (loss : ℝ) := 4 * drift width + 2 * loss + 2 * fee width

theorem cost_nonneg (width : ℕ) {loss : ℝ} (nonnegative : 0 ≤ loss) : 0 ≤ cost width loss := by
  have first := drift_nonneg width
  have second := fee_nonneg width
  unfold cost
  positivity

theorem cost_limit {width : ℕ → ℕ} {loss : ℕ → ℝ} (grows : Tendsto width atTop atTop)
    (small : Tendsto loss atTop (𝓝 0)) :
    Tendsto (fun index => cost (width index) (loss index)) atTop (𝓝 0) := by
  simpa only [cost, Function.comp_apply, mul_zero, add_zero] using ((((drift_limit.comp grows).const_mul 4).add
    (small.const_mul 2)).add ((fee_limit.comp grows).const_mul 2))

theorem prediction_eq (profile : Character.Profile) (side : Bool) (value : ℕ) :
    profile.prediction side value = predictionAt profile side value profile.logSize := by
  unfold Character.Profile.prediction Character.Profile.attenuation predictionAt
  rw [neg_mul]
  ring

theorem prediction_le (profile : Character.Profile) (side : Bool) (value : ℕ)
    (nonnegative : 0 ≤ profile.rate) (high : 0 ≤ profile.logSize) :
    profile.prediction side value ≤ 2 * profile.law.mass value := by
  rw [prediction_eq, predictionAt]
  have first := profile.law.mass_nonneg value
  have prod := mul_nonneg (profile.proportion_nonneg side) first
  have bound := amplitude_bound (coefficient_abs profile side value) nonnegative high
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans bound) prod).trans ?_
  rw [mul_comm _ (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left first (fraction_le profile side))
    (by norm_num)

variable {family : Family} {data : EndData} {width value : ℕ} {residue : ℕ → ℕ} {side : Bool}

theorem Typical.ordinary (typical : Typical (family.profile data width residue) data width
    residue side value) (large : 0 < log width) (small : drift width ≤ 1 / 2) :
    let profile := family.profile data width residue
    |data.blockRate width residue side value - profile.prediction side value| ≤
      cost width (2 * drift width) * profile.law.allowance (log width ^ (0.2 : ℝ)) value := by
  intro profile
  obtain ⟨tick, lower, _, close, bound⟩ := typical
  have rate : 0 ≤ profile.rate := sub_nonneg.mpr (family.beta_lt width).le
  have near : |predictionAt profile side value tick - 1 * profile.prediction side value| ≤
      1 * (2 * drift width) * profile.law.mass value := by
    rw [one_mul, one_mul, prediction_eq]
    exact near_ordinary large lower rate (profile.proportion_nonneg side) (fraction_le profile side)
      (profile.law.mass_nonneg value) (coefficient_abs profile side value) close
  have enough : 1 ≤ buffer width * 1 := by
    rw [mul_one]
    exact one_le_exp (rpow_nonneg large.le _)
  have result := absorb_block (drift_nonneg width) small zero_lt_one
    (mass_allowance profile.law width value) (prediction_le profile side value rate large.le)
    (mul_nonneg (by norm_num) (drift_nonneg width)) bound near
    (charge_bound data width residue value zero_lt_one enough)
  rwa [div_one] at result

theorem Typical.positive (typical : Typical (family.profile data width residue) data width
    residue side value) (large : 0 < log width) (small : drift width ≤ 1 / 2)
    (selected : (family.profile data width residue).coefficient side value = 1)
    (enough : 1 ≤ buffer width * ((family.profile data width residue).rate * log width)) :
    let profile := family.profile data width residue
    |((data.block width residue side value).card : ℝ) / (profile.rate * width) -
      profile.proportion side * profile.law.mass value| ≤
       cost width (drift width + 4 * (profile.rate * log width)) *
        profile.law.allowance (log width ^ (0.2 : ℝ)) value := by
  intro profile
  obtain ⟨tick, lower, upper, close, bound⟩ := typical
  have rate : 0 < profile.rate := sub_pos.mpr (family.beta_lt width)
  have pos := mul_pos rate large
  have nonnegative := profile.law.mass_nonneg value
  have target : profile.proportion side * profile.law.mass value ≤ 2 * profile.law.mass value :=
    mul_le_mul_of_nonneg_right ((fraction_le profile side).trans (by norm_num)) nonnegative
  have near : |predictionAt profile side value tick -
        profile.rate * log width * (profile.proportion side * profile.law.mass value)| ≤
      profile.rate * log width * (drift width + 4 * (profile.rate * log width)) *
        profile.law.mass value := by
    change profile.coefficient side value = 1 at selected
    rw [predictionAt, selected, one_mul]
    exact near_positive large lower upper rate.le (profile.proportion_nonneg side)
      (fraction_le profile side) nonnegative close
  have result := absorb_block (drift_nonneg width) small pos
    (mass_allowance profile.law width value) target
    (add_nonneg (drift_nonneg width) (mul_nonneg (by norm_num) pos.le)) bound near
    (charge_bound data width residue value pos enough)
  have rescale : data.blockRate width residue side value / (profile.rate * log width) =
      ((data.block width residue side value).card : ℝ) / (profile.rate * width) := by
    rw [EndData.blockRate, div_div_eq_mul_div, div_div, mul_left_comm,
      ← mul_assoc, mul_div_mul_right _ _ large.ne']
  rw [rescale] at result
  exact result

end Jacobsthal.Page
