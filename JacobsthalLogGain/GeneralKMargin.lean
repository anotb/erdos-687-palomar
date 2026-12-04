/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.FixedGeneralK
public import JacobsthalLogGain.SharpProgression

@[expose] public section

namespace LogGain.GeneralK
open Filter Asymptotics

theorem signed_log_1_32_of_core
    (initial : FixedTransfer.BaseAt ((339:ℝ)/10000)) :
    (fun k : ℕ => (jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(1/32:ℝ)) := by
  have h := signed_fixed_of_estimates (κ := 1/64) (ε := 1/10000)
    (c := 339/10000) (P := 214/100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) initial LogGain.ProgressionBridge.sharp_progression_214
  norm_num only [show (2:ℝ)*(1/64) = 1/32 by norm_num] at h
  exact h

end LogGain.GeneralK
