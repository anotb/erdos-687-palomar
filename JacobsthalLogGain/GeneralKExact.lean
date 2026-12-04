/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.GeneralKMargin
public import JacobsthalLogGain.GeneralKMarginEighth
public import JacobsthalLogGain.HighRetentionCore
public import JacobsthalLogGain.HighRetentionEighth

@[expose] public section

namespace LogGain.GeneralK
open Filter Asymptotics

/-- Arbitrary positive moduli, all signed interval starts, and the
    conventional infimum of guaranteed lengths (Formal Conjectures #970). -/
theorem signed_jacobsthal_log_1_32 :
    (fun k : ℕ => (jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(1/32:ℝ)) :=
  signed_log_1_32_of_core LogGain.Source.sharp_core_pointwise

/-- Arbitrary positive moduli, all signed interval starts, and the
    conventional infimum of guaranteed lengths (Formal Conjectures #970),
    with exponent `1/8`. -/
theorem signed_jacobsthal_log_1_8 :
    (fun k : ℕ => (jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(1/8:ℝ)) :=
  signed_log_1_8_of_core LogGain.Source.eighth_core_pointwise

end LogGain.GeneralK
