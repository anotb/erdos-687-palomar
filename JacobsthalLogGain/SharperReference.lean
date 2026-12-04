/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.ReferenceCoefficients
public import OAI.NumberTheory.Jacobsthal.Estimates.SourceRootReference

@[expose] public section

/-! A lower bound for the limiting coefficient using OpenAI's original
    bound of 0.37 on the tail and its closed forms for the first three losses. -/
namespace LogGain.SharperReference
open OAI.Erdos970
open ErdosOmissionBindings ErdosOmissionTail ErdosContinuousOmission
open ErdosBoundaryIntegral ErdosBoundaryLoss
open Erdos970Dependency.InvariantCostBound NumberTheoryLean.BuchstabBridge

private theorem first_three_lt :
    (∑ n ∈ Finset.range 3, omissionLossTerm n) < (2131596:ℝ)/1000000 := by
  have h : omissionLossTerm 0 + omissionLossTerm 1 + omissionLossTerm 2 <
      (2131596:ℝ)/1000000 := by
    rw [actual_first_loss_eq_one, actual_second_loss_value, actual_third_loss_value]
    linarith [loss_two_lt, loss_three_lt]
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] using h

theorem integral_gt : (165:ℝ)/1000 < signedCoefficientI := by
  have hfirst := first_three_lt
  have htail := actual_omission_tail_lt
  have hsplit := actual_loss_summable.sum_add_tsum_nat_add 3
  have htotal := actual_signed_loss_series
  linarith

theorem cost_lt : costMass < (15:ℝ)/2 := by
  have h := costMass_le
  change costMass ≤ 2 * (2 * Real.exp Real.eulerMascheroniConstant) at h
  linarith [exp_gamma_lt]

theorem reference_margin :
    (34:ℝ)/1000 < -(1:ℝ)/100 + 2*signedCoefficientI/costMass := by
  have h : (44:ℝ)/1000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ costMass_pos).mpr
    linarith [cost_lt, integral_gt]
  linarith

end LogGain.SharperReference
