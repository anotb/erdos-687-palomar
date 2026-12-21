-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPrimeBlocks

@[expose] public section

open Real Finset Filter
open scoped Topology Classical

noncomputable section

namespace Jacobsthal.EndData

def PositiveApprox (data : EndData) (width : ℕ) (residue : ℕ → ℕ)
    (profile : Character.Profile) (error : ℝ) : Prop :=
  ∀ side, ∀ value ∈ profile.law.samples, profile.coefficient side value = 1 →
    |((data.block width residue side value).card : ℝ) / (profile.rate * (width : ℝ)) -
      profile.proportion side * profile.law.mass value| ≤
        error * profile.law.allowance (log width ^ (0.2 : ℝ)) value

theorem LayerParams.positive_expansion {data : EndData} {width : ℕ} {residue : ℕ → ℕ}
    {profile : Character.Profile} (params : data.LayerParams width residue profile.law)
    {error : ℝ} (nonneg : 0 ≤ error) (bound : data.PositiveApprox width residue profile error) :
    |((data.positive width residue profile).card : ℝ) / (profile.rate * (width : ℝ)) -
      profile.positiveMass| ≤ 6 * error := by
  let actual (side : Bool) (value : ℕ) :=
    if profile.coefficient side value = 1 then
      ((data.block width residue side value).card : ℝ) / (profile.rate * (width : ℝ)) else 0
  let expected (side : Bool) (value : ℕ) :=
    if profile.coefficient side value = 1 then profile.proportion side * profile.law.mass value else 0
  have first : ((data.positive width residue profile).card : ℝ) / (profile.rate * (width : ℝ)) =
      ∑ side : Bool, ∑ value ∈ profile.law.samples, actual side value := by
    rw [positive, params.layer_card]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_div, ite_div, zero_div, actual]
  have second : profile.positiveMass =
      ∑ side : Bool, ∑ value ∈ profile.law.samples, expected side value := by
    unfold Character.Profile.positiveMass
    simp only [mul_sum, sum_filter, expected, mul_ite, mul_zero]
  rw [first, second]
  apply profile.law.error_sum (rpow_nonneg (log_nonneg params.large) _) params.cutoff nonneg
  intro side value member
  by_cases chosen : profile.coefficient side value = 1
  · simpa only [actual, expected, ite_eq_left chosen] using bound side value member chosen
  · simp only [actual, expected, ite_eq_right chosen, sub_zero, abs_zero]
    have pos := profile.law.mass_nonneg value
    have low := log_nonneg params.large
    unfold Character.Law.allowance
    positivity

theorem positive_of_blocks {width : ℕ → ℕ} {residue : ℕ → ℕ → ℕ} {data : ℕ → EndData}
    {profiles : ℕ → Character.Profile} {errors : ℕ → ℝ}
    (params : ∀ᶠ index in atTop, (data index).LayerParams (width index) (residue index)
      (profiles index).law)
    (small : Tendsto errors atTop (𝓝 0))
    (estimates : ∀ᶠ index in atTop, 0 ≤ errors index ∧
      (data index).PositiveApprox (width index) (residue index) (profiles index) (errors index)) :
    Tendsto (fun index =>
      (((data index).positive (width index) (residue index) (profiles index)).card : ℝ) /
        ((profiles index).rate * (width index : ℝ)) - (profiles index).positiveMass)
      atTop (𝓝 0) := by
  have allowance := small.const_mul 6
  rw [mul_zero] at allowance
  have lower := allowance.neg
  rw [neg_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower allowance ?_ ?_
  · filter_upwards [params, estimates] with index facts pair
    exact (abs_le.mp (facts.positive_expansion pair.1 pair.2)).1
  · filter_upwards [params, estimates] with index facts pair
    exact (abs_le.mp (facts.positive_expansion pair.1 pair.2)).2

end Jacobsthal.EndData
