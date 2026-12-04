/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.FixedGeneralK
public import JacobsthalLogGain.SharpProgressionTight

@[expose] public section

namespace LogGain.GeneralK
open Filter Asymptotics

theorem signed_log_1_8_of_core
    (initial : FixedTransfer.BaseAt ((1251:ℝ)/10000)) :
    (fun k : ℕ => (jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(1/8:ℝ)) := by
  have h := signed_fixed_of_estimates (κ := 1/16) (ε := 1/100000)
    (c := 1251/10000) (P := 2001/1000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) initial LogGain.ProgressionBridge.sharp_progression_2001
  norm_num only [show (2:ℝ)*(1/16) = 1/8 by norm_num] at h
  exact h

end LogGain.GeneralK
