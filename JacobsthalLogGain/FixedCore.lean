/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.RetentionBudget
public import JacobsthalLogGain.RetentionNormalization
public import JacobsthalLogGain.Core

@[expose] public section

/-! The retained coefficient is explicit. No chosen witness of an
    existential theorem is assumed to equal a numerical constant. -/
namespace LogGain.Source
open Set Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open SourceRootReference ErdosSourceReferenceMargin ErdosInverseBoxHeight
open ErdosBoundaryIntegral Erdos970Dependency.InvariantCostBound
open ErdosCorrectionLimit LogarithmicBinPartition ReferenceAdmission
open scoped Topology

theorem core_at_retention {A s t : ℝ} (hA : 0 < A)
    (href : A < -(1:ℝ)/100+2*signedCoefficientI/costMass)
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht4 : 4*t < 1) :
    ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      (A*s^2*(1-4*t)) * Real.log (Real.log z) * ((lengthAt z : ℝ)/(Real.log z)^2)
        ≤ ((LogGain.survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ) := by
  have hlim := actual_sourceReference_tendsto.eventually
    (Ioi_mem_nhds (mul_lt_mul_of_pos_left href (Real.exp_pos Real.eulerMascheroniConstant)))
  have hpoly : ∀ᶠ z : ℝ in atTop,
      Real.exp Real.eulerMascheroniConstant*A ≤ (sourceB z)^2 *
        referencePolynomial (sourceW z) (sourcePrimeSet (sourceW z) z)
          (sourceRootNode (1/100) z).side (sourceRootNode (1/100) z).gap := by
    filter_upwards [hlim, source_root_eventually_data, eventually_gt_atTop (1:ℝ)]
      with z hl hD hz
    rw [← source_reference_root_polynomial (1/100) z hz hD.2.2.1]
    exact le_of_lt hl
  have hroot := LogGainRoot.survivors_of_margin (Real.exp Real.eulerMascheroniConstant*A) t
    (mul_pos (Real.exp_pos _) hA) ht ht4 hpoly
  have normalized := normalized_at_of_root (sourceRootNode (1/100)) SmallSieveFinite.smallEuler
    ((Real.exp Real.eulerMascheroniConstant*A)*(1-4*t)) hroot
  rw [show A*s^2*(1-4*t)=(A*(1-4*t))*s^2 by ring]
  apply core_from_raw (mul_pos hA (sub_pos.mpr ht4)) hs hs1
  simpa only [mul_assoc] using normalized

theorem core_fixed : ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    ((1:ℝ)/800) * Real.log (Real.log z) * ((lengthAt z : ℝ)/(Real.log z)^2)
      ≤ ((LogGain.survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ) := by
  have h := core_at_retention (A := 1/100) (s := 1/2) (t := 1/100)
    (by norm_num) (lt_trans (by norm_num : (1:ℝ)/100 < 2/100)
      ErdosPositiveReference.source_reference_coefficient_margin)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with z hz hl
  intro a
  apply le_trans _ (hz a)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right (by norm_num) (Real.log_pos hl).le

end LogGain.Source
