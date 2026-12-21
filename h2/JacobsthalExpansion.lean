-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCutoffMass
public import JacobsthalLayerSplit

@[expose] public section

open Real Finset Filter
open scoped Topology Classical

noncomputable section

namespace Jacobsthal.Character

def Law.allowance (law : Law) (level : ℝ) (value : ℕ) :=
  law.mass value + (value : ℝ)⁻¹ / (1 + level) + 1 / ((law.cutoff : ℝ) + 1)

theorem Law.allowance_sum (law : Law) {level : ℝ} (positive : 0 ≤ level)
    (cut : law.cutoff = ⌊exp level⌋₊) :
    ∑ value ∈ law.samples, law.allowance level value ≤ 3 := by
  have included : law.samples ⊆ Icc 1 ⌊exp level⌋₊ := by
    intro value member
    obtain ⟨small, nonzero, _⟩ := mem_filter.mp member
    rw [← cut]
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr nonzero, Nat.le_of_lt_succ (mem_range.mp small)⟩
  have harmonic : ∑ value ∈ law.samples, (value : ℝ)⁻¹ ≤ 1 + level := by
    refine (sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => by positivity)).trans ?_
    simpa only [log_exp] using H2ANT.AnalyticTools.Summation.sum_inv_le_one_add_log (one_le_exp positive)
  have count : (law.samples.card : ℝ) ≤ (law.cutoff : ℝ) + 1 := by
    exact_mod_cast (card_le_card (show law.samples ⊆ range (law.cutoff + 1) from
      filter_subset _ _)).trans_eq (card_range _)
  simp only [allowance, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
  linarith only [law.total_le, (div_le_one (by positivity : 0 < 1 + level)).mpr harmonic,
    (div_le_one (by positivity : 0 < (law.cutoff : ℝ) + 1)).mpr count]

def Profile.prediction (profile : Profile) (side : Bool) (value : ℕ) :=
  profile.proportion side * (profile.law.mass value *
    (1 - profile.attenuation * profile.coefficient side value))

theorem Profile.prediction_sum (profile : Profile) :
    (∑ side : Bool, ∑ value ∈ profile.law.samples, profile.prediction side value) =
      (∑ value ∈ profile.law.samples, profile.law.mass value) -
        profile.attenuation * profile.expectation := by
  conv_rhs =>
    lhs
    rw [← one_mul (∑ value ∈ profile.law.samples, profile.law.mass value),
      ← profile.proportion_sum, sum_mul]
  unfold expectation average
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun side _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun value _ => ?_
  unfold prediction
  ring

theorem Law.error_sum (law : Law) {level error : ℝ} (positive : 0 ≤ level)
    (cut : law.cutoff = ⌊exp level⌋₊) (nonneg : 0 ≤ error)
    {actual expected : Bool → ℕ → ℝ}
    (perBlock : ∀ side, ∀ value ∈ law.samples,
      |actual side value - expected side value| ≤ error * law.allowance level value) :
    |(∑ side : Bool, ∑ value ∈ law.samples, actual side value) -
      (∑ side : Bool, ∑ value ∈ law.samples, expected side value)| ≤ 6 * error := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _side : Bool, error * 3 := by
      apply sum_le_sum
      intro side _
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (perBlock side)).trans ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (law.allowance_sum positive cut) nonneg
    _ = _ := by simp; ring

end Jacobsthal.Character

namespace Jacobsthal.EndData

def blockRate (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) :=
  ((data.block width residue side value).card : ℝ) / ((width : ℝ) / log width)

theorem LayerParams.expansion {data : EndData} {width : ℕ} {residue : ℕ → ℕ}
    {profile : Character.Profile} (params : data.LayerParams width residue profile.law)
    {error : ℝ} (nonneg : 0 ≤ error)
    (localBound : ∀ side, ∀ value ∈ profile.law.samples,
      |data.blockRate width residue side value - profile.prediction side value| ≤
        error * profile.law.allowance (log width ^ (0.2 : ℝ)) value) :
    |((data.initial width residue).card : ℝ) / ((width : ℝ) / log width) -
      ((∑ value ∈ profile.law.samples, profile.law.mass value) -
        profile.attenuation * profile.expectation)| ≤ 6 * error := by
  have blocks := params.layer_card (fun _ _ => True)
  simp only [ite_true] at blocks
  rw [initial, blocks, ← profile.prediction_sum]
  simp only [Nat.cast_sum, sum_div]
  exact profile.law.error_sum (rpow_nonneg (log_nonneg params.large) _)
    params.cutoff nonneg localBound

end Jacobsthal.EndData
