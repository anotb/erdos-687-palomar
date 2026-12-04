/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.ExplicitUnrestricted
public import JacobsthalLogGain.GeneralKExact
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace LogGain
open Filter Asymptotics

-- Expanding the covering predicate and natural supremum gives the definitions
-- in FormalConjectures/{GreensOpenProblems/46,ErdosProblems/687}.lean at
-- d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af.
example : Y = fun x : ℕ =>
    sSup {y : ℕ | ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y,
      ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]} := rfl

private theorem strict_comparison_general (a : ℝ) {δ : ℝ} (hd : 0 < δ) :
    (fun x : ℕ => (x : ℝ)^2/(Real.log x)^(a + δ)) =o[atTop]
      (fun x : ℕ => (x : ℝ)^2/((Real.log x)^a * (Real.log (Real.log x))^2)) := by
  have tend_log : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have eventual_log : ∀ᶠ x : ℕ in atTop, 1 < Real.log x :=
    tend_log.eventually_gt_atTop 1
  have eventual_x : ∀ᶠ x : ℕ in atTop, 0 < (x : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 0
  apply (isLittleO_iff_tendsto' ?_).2
  · have h := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hd).comp_tendsto tend_log).tendsto_div_nhds_zero
    apply h.congr'
    filter_upwards [eventual_x, eventual_log] with x hx hl
    change (Real.log (Real.log (x:ℝ))) ^ (2:ℝ) / (Real.log x)^δ =
      ((x:ℝ)^2/(Real.log x)^(a+δ))/((x:ℝ)^2/((Real.log x)^a*(Real.log (Real.log x))^2))
    have hlp : 0 < Real.log (x:ℝ) := by linarith
    rw [Real.rpow_two, Real.rpow_add hlp]
    field_simp [hx.ne', (Real.rpow_pos_of_pos hlp a).ne', (Real.log_pos hl).ne',
      (Real.rpow_pos_of_pos hlp δ).ne']
  · filter_upwards [eventual_x, eventual_log] with x hx hl
    have hlp : 0 < Real.log (x:ℝ) := by linarith
    have hllp := Real.log_pos hl
    exact fun h => False.elim ((ne_of_gt (div_pos (sq_pos_of_pos hx)
      (mul_pos (Real.rpow_pos_of_pos hlp a) (sq_pos_of_pos hllp)))) h)

theorem strictly_improves_comparison_bound :
    (fun x : ℕ => (Y x : ℝ)) =o[atTop]
      (fun x : ℕ => (x : ℝ)^2/((Real.log x)^2 * (Real.log (Real.log x))^2)) := by
  have h := Verified.one_thirty_second.trans_isLittleO
    (strict_comparison_general 2 (δ := (1/32 : ℝ)) (by norm_num))
  simpa only [Real.rpow_two] using h

theorem strictly_improves_jacobsthal_bound :
    (fun k : ℕ => (GeneralK.jacobsthalFunction k : ℝ)) =o[atTop]
      (fun k : ℕ => (k : ℝ)^2/(Real.log (Real.log k))^2) := by
  have h := strict_comparison_general 0 (δ := (1/32 : ℝ)) (by norm_num)
  simp only [zero_add, Real.rpow_zero, one_mul] at h
  exact GeneralK.signed_jacobsthal_log_1_32.trans_isLittleO h

end LogGain

