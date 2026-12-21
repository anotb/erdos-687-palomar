-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPathLaw
public import JacobsthalExtension

@[expose] public section

open Real Filter Finset

namespace Jacobsthal.Signed.Boundary

open Denominator Buchstab

theorem panel_scale {coeff : ℝ} (pos : 0 < coeff) :
    ∀ᶠ width : ℕ in atTop, ∀ child : ℕ, coeff * targetHeight width / 2 ≤ log child →
      ∀ prime ∈ firstPanel child,
        1000 * log (log width) * exp (0.008 * log (log width)) ≤ log ((child - 1) / prime : ℕ) := by
  have decay := (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 0.002)).tendsto_div_nhds_zero
  filter_upwards [targetHeight_grows.eventually_ge_atTop (4000 / coeff),
    log_budget_limit.eventually_gt_atTop 0,
    loglog_budget_limit.eventually (decay.eventually_le_const
      (by positivity : 0 < coeff / 4000))] with width large positive small child high prime member
  have enough : 2000 ≤ log child := by linarith [(div_le_iff₀ pos).mp large]
  have scale := (panel_height enough member).2.2
  let ell := log (log width)
  change ell ^ 1 / exp (0.002 * ell) ≤ coeff / 4000 at small
  rw [pow_one, div_le_iff₀ (exp_pos _)] at small
  have identity : exp (0.002 * ell) * exp (0.008 * ell) = targetHeight width := by
    rw [← exp_add, targetHeight, rpow_def_of_pos positive]
    unfold ell
    congr 1
    ring
  have compare := mul_le_mul_of_nonneg_right small (exp_pos (0.008 * ell)).le
  rw [mul_assoc, identity] at compare
  change 1000 * ell * exp (0.008 * ell) ≤ _
  linarith only [compare, high, scale, enough]

theorem usable_panels {coeff : ℝ} (pos : 0 < coeff) :
    ∀ᶠ width : ℕ in atTop, ∀ child : ℕ, coeff * targetHeight width / 2 ≤ log child →
    ∀ prime ∈ firstPanel child, ∀ start : ℕ,
      let height := log ((child - 1) / prime : ℕ)
      let ell := log (log width)
      0.36 * height ≤ log start → log (2 * (start : ℝ)) ≤ 0.365 * height →
      ∃ chosen, Extension ell height (log start) chosen ∧
        10 ≤ height - log start ∧ gain ell ≤ (height - log start) / 10 := by
  filter_upwards [panel_scale pos, loglog_budget_limit.eventually extension_exists,
    loglog_budget_limit.eventually_ge_atTop 1000] with width high extend big child long prime member start
  intro height ell lower upper
  have enough : 1000 * ell * exp (0.008 * ell) ≤ height := high child long prime member
  change 1000 ≤ ell at big
  have huge : 8 * ell ^ 2 ≤ height := by nlinarith [add_one_le_exp (0.008 * ell)]
  have strict : 0 < height := by nlinarith
  have startPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg start)).mp (by linarith))
  rw [log_mul (by norm_num) startPos.ne'] at upper
  have small : log start ≤ 0.365 * height := by linarith [log_two_gt_d9]
  obtain ⟨chosen, eligible⟩ := extend height (log start) enough lower small
  exact ⟨chosen, eligible, by nlinarith, by unfold gain; linarith⟩

end Jacobsthal.Signed.Boundary
