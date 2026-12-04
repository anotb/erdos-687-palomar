/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.CoreCoordinates
public import OAI.NumberTheory.Jacobsthal.Conclusions.SourceRootCompletion
public import OAI.NumberTheory.Jacobsthal.Sieve.ClosedEulerIndividualUpper

@[expose] public section

/-! Apply the two pinned source declarations rather than postulating them. -/
namespace LogGain.Source
open Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean

theorem source_euler_mertens : ∀ᶠ w : ℝ in atTop,
    (Real.exp (-Real.eulerMascheroniConstant)/2) / Real.log w ≤
      SmallSieveFinite.smallEuler ⌊w⌋₊ := by
  filter_upwards [ErdosInverseEuler.smallEuler_log_bounds] with w hw
  calc
    _ = Real.exp (-Real.eulerMascheroniConstant) / (2*Real.log w) := by ring
    _ ≤ _ := hw.2.2.1

theorem core : LogGain.CoreEstimate := by
  apply core_of_normalized_count (euler := SmallSieveFinite.smallEuler)
  · obtain ⟨c,hc,hroot⟩ := Erdos970Final.source_root_survivor_lower
    exact ⟨c,hc, normalized_at_of_root (ErdosCorrectionLimit.sourceRootNode (1/100)) _ c hroot⟩
  · exact ⟨Real.exp (-Real.eulerMascheroniConstant)/2, by positivity, source_euler_mertens⟩

end LogGain.Source
