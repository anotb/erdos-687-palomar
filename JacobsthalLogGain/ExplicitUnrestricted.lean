/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.HighRetentionCore
public import JacobsthalLogGain.HighRetentionEighth
public import JacobsthalLogGain.SharpProgression
public import JacobsthalLogGain.SharpProgressionTight
public import JacobsthalLogGain.FixedTransfer

@[expose] public section

namespace LogGain.Verified
open Filter Asymptotics

/-- The unrestricted covering bound for Erdős problem 687. -/
theorem one_thirty_second :
    (fun x : ℕ => (Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2 + (1/32 : ℝ))) := by
  rw [show (1/32 : ℝ) = 2 * (1/64 : ℝ) by norm_num]
  exact FixedTransfer.fixed_power (κ := 1/64) (ε := 1/10000) (c := 339/10000)
    (P := 214/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Source.sharp_core_pointwise ProgressionBridge.sharp_progression_214

/-- The unrestricted covering bound for Erdős problem 687 with exponent `2 + 1/8`. -/
theorem one_eighth :
    (fun x : ℕ => (Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log (x : ℝ))^(2 + (1/8 : ℝ))) := by
  rw [show (1/8 : ℝ) = 2 * (1/16 : ℝ) by norm_num]
  exact FixedTransfer.fixed_power (κ := 1/16) (ε := 1/100000) (c := 1251/10000)
    (P := 2001/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Source.eighth_core_pointwise ProgressionBridge.sharp_progression_2001

end LogGain.Verified
