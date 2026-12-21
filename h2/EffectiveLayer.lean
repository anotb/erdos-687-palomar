-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalMassFormulas
public import JacobsthalScarcity

@[expose] public section

open Filter Real

namespace Jacobsthal.Page.Family

private theorem sample_floor : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ), data.Parameters width →
      let distribution := law data width residue
      1 - 1 / 2000 ≤ ∑ value ∈ distribution.samples, distribution.mass value := by
  have grows : Tendsto (fun width : ℕ ↦ log width ^ (0.1 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).comp log_budget_limit
  filter_upwards [grows.eventually_ge_atTop 16000,
    grows.eventually_ge_atTop H2ANT.PrimeDistribution.mertensOneBound]
    with width high large data residue shape distribution
  let height := log width ^ (0.1 : ℝ)
  change 16000 ≤ height at high
  have positive : 0 < height := by linarith only [high]
  have cutoff : distribution.cutoff = ⌊exp (height ^ 2)⌋₊ := by
    change ⌊exp (log width ^ (0.2 : ℝ))⌋₊ = _
    rw [show height ^ 2 = log width ^ (0.2 : ℝ) by
      unfold height
      rw [← rpow_mul_natCast (log_natCast_nonneg width)]
      norm_num]
  have small : ∀ prime ∈ distribution.pool, prime ≤ ⌊exp height⌋₊ :=
    fun prime member ↦ ((pool_iff data width residue prime).mp member).2.1.trans_eq shape.low_eq
  refine le_trans (sub_le_sub_left ?_ 1)
    (distribution.sample_lower (sq_pos_of_pos positive) cutoff positive.le small)
  rw [div_le_iff₀ (by positivity), sq]
  calc
    _ ≤ 4 * (height + height) :=
      mul_le_mul_of_nonneg_left (add_le_add_right large height) (by norm_num)
    _ = 1 / 2000 * (16000 * height) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right high positive.le) (by norm_num)

private theorem profile_bounds {profile : Character.Profile}
    (strong : 997 / 1000 ≤ profile.attenuation * profile.expectation) :
    997 / 1000 ≤ profile.expectation ∧ profile.rate * profile.logSize ≤ 1 / 300 := by
  rw [Character.Profile.attenuation, exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)] at strong
  have compare := (mul_le_mul_of_nonneg_left (add_one_le_exp (profile.rate * profile.logSize))
    (by norm_num : (0 : ℝ) ≤ 997 / 1000)).trans strong
  constructor
  · linarith only [compare, profile.exponent_nonneg]
  · linarith only [compare, profile.expectation_le]

def LayerAt (family : Family) (width : ℕ) : Prop :=
    ∀ (data : EndData) (residue : ℕ → ℕ), data.Parameters width →
      ((data.initial width residue).card : ℝ) / ((width : ℝ) / log width) ≤ 1 / 500 →
      let profile := family.profile data width residue
      0 < profile.conductor ∧ profile.conductor ∣ 2 * data.denominator ∧
        profile.rate * log width ≤ 1 / 300 ∧
        1 / 2 ≤ ((data.positive width residue profile).card : ℝ) / (profile.rate * (width : ℝ))

theorem fixed_layer (family : Family) : ∀ᶠ width : ℕ in atTop, family.LayerAt width := by
  filter_upwards [family.typical, family.buffer_bound, sample_floor,
    log_budget_limit.eventually_ge_atTop 16,
    drift_limit.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 120000),
    fee_limit.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 120000)]
    with width typical available samples high slow cheap data residue shape sparse profile
  have params := family.params residue shape high
  have positive : 0 < log width := by linarith only [high]
  have narrow : drift width ≤ 1 / 2 := by linarith only [slow]
  have ordinary : data.BlockApprox width residue profile (cost width (2 * drift width)) :=
    fun side value member ↦ (typical data residue side value shape member).ordinary positive narrow
  have first := (abs_le.mp (params.expansion (profile := profile)
    (cost_nonneg _ (mul_nonneg (by norm_num) (drift_nonneg width))) ordinary)).1
  have mass : 1 - 1 / 2000 ≤ ∑ value ∈ profile.law.samples, profile.law.mass value :=
    samples data residue shape
  have strong : 997 / 1000 ≤ profile.attenuation * profile.expectation := by
    unfold cost at first
    linarith only [first, mass, slow, cheap, sparse]
  obtain ⟨mean, rate⟩ := profile_bounds strong
  change profile.rate * log width ≤ 1 / 300 at rate
  have dominant : 1 / 2 < profile.expectation := by linarith only [mean]
  obtain ⟨present, divides, _⟩ := Character.Profile.conductor_restriction dominant
  refine ⟨present, divides, rate, ?_⟩
  have enough := available data residue shape present divides
  have nonnegative : 0 ≤ profile.rate * log width := profile.exponent_nonneg
  have selected : data.PositiveApprox width residue profile
      (cost width (drift width + 4 * (profile.rate * log width))) :=
    fun side value member chosen ↦
      (typical data residue side value shape member).positive positive narrow chosen enough
  have second := (abs_le.mp (params.positive_expansion (profile := profile)
    (cost_nonneg _ (add_nonneg (drift_nonneg width)
      (mul_nonneg (by norm_num) nonnegative))) selected)).1
  unfold cost at second
  linarith only [second, mean, rate, slow, cheap, (Character.Profile.positive_mass_bounds dominant).1]

end Jacobsthal.Page.Family
