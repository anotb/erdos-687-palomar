/- SPDX-License-Identifier: Apache-2.0 -/
module

/-
`weighted_tail5_hasSum` and `omission_tail4_le` adapt `weighted_log_two_tail_hasSum` and
`actual_omission_tail_lt` from OpenAI's ExponentialTailBound.lean and SourceRootReference.lean
at commit fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb (Apache 2.0), starting at the fifth loss.
-/
public import JacobsthalLogGain.LossFour
public import JacobsthalLogGain.CostMassBound

@[expose] public section

/-! The reference margin needed for the exponent `2 + 1/8`: the exact first four
    losses, OpenAI's factorial majorant for the losses from the fifth on, and the
    cost-mass bound of `CostMassBound`. -/
namespace LogGain.EighthReference
open OAI.Erdos970
open ErdosOmissionBindings ErdosOmissionTail ErdosContinuousOmission
open ErdosBoundaryIntegral ErdosBoundaryLoss
open Erdos970Dependency.InvariantCostBound
open LogGain.LossFour

theorem weighted_tail5_hasSum :
    HasSum (fun n : ℕ => weightedExpTerm (Real.log 2) (n+5))
      (1+2*Real.log 2-(5:ℝ)/2*(Real.log 2)^2-(8:ℝ)/3*(Real.log 2)^3
        -(25:ℝ)/24*(Real.log 2)^4) := by
  have hh := (hasSum_nat_add_iff' 5).mpr (weightedExpTerm_hasSum (Real.log 2))
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  convert! hh using 1
  norm_num [weightedExpTerm, expTerm, Finset.sum_range_succ]
  ring

/-- The losses from the fifth on, bounded by the factorial majorant. -/
theorem omission_tail4_le :
    (∑' n : ℕ, omissionLossTerm (n+4)) ≤
      (1:ℝ)/2*(3/Real.log 2-2)*(1+2*Real.log 2-(5:ℝ)/2*(Real.log 2)^2
        -(8:ℝ)/3*(Real.log 2)^3-(25:ℝ)/24*(Real.log 2)^4) := by
  have hl : Summable (fun n : ℕ => omissionLossTerm (n+4)) :=
    actual_loss_summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hu := weighted_tail5_hasSum.summable.mul_left ((1:ℝ)/2*(3/Real.log 2-2))
  have hb : ∀ n : ℕ, omissionLossTerm (n+4) ≤
      (1:ℝ)/2*(3/Real.log 2-2)*weightedExpTerm (Real.log 2) (n+5) := by
    intro n
    have h := actual_omission_factorial_bound (n+1)
    rw [show n+1+3 = n+4 by omega, show n+1+4 = n+5 by omega] at h
    exact h
  have hh := hl.tsum_le_tsum hb hu
  rw [tsum_mul_left, weighted_tail5_hasSum.tsum_eq] at hh
  exact hh

theorem integral_gt_eighth : (3328:ℝ)/10000 < signedCoefficientI := by
  have hsplit := actual_loss_summable.sum_add_tsum_nat_add 4
  have htotal := actual_signed_loss_series
  have htail := omission_tail4_le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  rw [actual_first_loss_eq_one, actual_second_loss_value, actual_third_loss_value,
    fourth_loss_value] at hsplit
  unfold L4closed at hsplit
  have hlo : (6931471803:ℝ)/10^10 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hhi : Real.log 2 < (6931471808:ℝ)/10^10 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  set l := Real.log 2 with hl_def
  have hl0 : (0:ℝ) ≤ (6931471803:ℝ)/10^10 := by norm_num
  have hlpos : 0 < l := lt_of_le_of_lt hl0 hlo
  have h2lo : ((6931471803:ℝ)/10^10)^2 < l^2 := pow_lt_pow_left₀ hlo hl0 (by norm_num)
  have h3lo : ((6931471803:ℝ)/10^10)^3 < l^3 := pow_lt_pow_left₀ hlo hl0 (by norm_num)
  have h4lo : ((6931471803:ℝ)/10^10)^4 < l^4 := pow_lt_pow_left₀ hlo hl0 (by norm_num)
  have h2hi : l^2 < ((6931471808:ℝ)/10^10)^2 := pow_lt_pow_left₀ hhi hlpos.le (by norm_num)
  have h3hi : l^3 < ((6931471808:ℝ)/10^10)^3 := pow_lt_pow_left₀ hhi hlpos.le (by norm_num)
  have h4hi : l^4 < ((6931471808:ℝ)/10^10)^4 := pow_lt_pow_left₀ hhi hlpos.le (by norm_num)
  -- the factorial majorant: both factors are positive and bounded above
  have hF0 : 0 < 3/l-2 := by
    have : 3/l > 2 := by
      rw [gt_iff_lt, lt_div_iff₀ hlpos]
      linarith
    linarith
  have hF : 3/l-2 < 3/((6931471803:ℝ)/10^10)-2 := by
    have := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 3) (by norm_num) hlo
    linarith
  have hQ0 : 0 ≤ 1+2*l-(5:ℝ)/2*l^2-(8:ℝ)/3*l^3-(25:ℝ)/24*l^4 := by
    nlinarith
  have hQ : 1+2*l-(5:ℝ)/2*l^2-(8:ℝ)/3*l^3-(25:ℝ)/24*l^4 ≤
      1+2*((6931471808:ℝ)/10^10)-(5:ℝ)/2*((6931471803:ℝ)/10^10)^2
        -(8:ℝ)/3*((6931471803:ℝ)/10^10)^3-(25:ℝ)/24*((6931471803:ℝ)/10^10)^4 := by
    linarith
  have hprod : (1:ℝ)/2*(3/l-2)*(1+2*l-(5:ℝ)/2*l^2-(8:ℝ)/3*l^3-(25:ℝ)/24*l^4) ≤
      (1:ℝ)/2*((3/((6931471803:ℝ)/10^10)-2)*
        (1+2*((6931471808:ℝ)/10^10)-(5:ℝ)/2*((6931471803:ℝ)/10^10)^2
          -(8:ℝ)/3*((6931471803:ℝ)/10^10)^3-(25:ℝ)/24*((6931471803:ℝ)/10^10)^4)) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul hF.le hQ hQ0 (by norm_num)
  have hnum : (3328:ℝ)/10000 < 8/3 - (1 + (-(35:ℝ)/36-l^2+3*l)
      + ((623:ℝ)/432-(19:ℝ)/12*l+(1:ℝ)/3*l^2)
      + (-(323:ℝ)/288 + (443:ℝ)/432*l + (71:ℝ)/72*l^2 + (5:ℝ)/18*l^3 - (1:ℝ)/12*l^4))
      - (1:ℝ)/2*((3/((6931471803:ℝ)/10^10)-2)*
        (1+2*((6931471808:ℝ)/10^10)-(5:ℝ)/2*((6931471803:ℝ)/10^10)^2
          -(8:ℝ)/3*((6931471803:ℝ)/10^10)^3-(25:ℝ)/24*((6931471803:ℝ)/10^10)^4)) := by
    norm_num
    nlinarith
  linarith

theorem reference_margin_eighth :
    (1252:ℝ)/10000 < -(1:ℝ)/100 + 2*signedCoefficientI/costMass := by
  have hI := integral_gt_eighth
  have hM := LogGain.CostBound.costMass_lt
  have hpos := costMass_pos
  have h : (1352:ℝ)/10000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ hpos).mpr
    linarith
  linarith

end LogGain.EighthReference
