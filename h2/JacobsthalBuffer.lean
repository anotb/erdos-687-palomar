-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAllowance

@[expose] public section

open Filter Real

namespace Jacobsthal.Page

theorem Family.buffer_bound (family : Family) : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ), data.Parameters width →
      let profile := family.profile data width residue
      0 < profile.conductor → profile.conductor ∣ 2 * data.denominator →
        1 ≤ buffer width * (profile.rate * log width) := by
  obtain ⟨gap, positive, separation⟩ := family.gap
  have grows : Tendsto (fun width : ℕ => log width ^ ((0.05 : ℝ) - 0.04)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05 - 0.04)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, grows.eventually_ge_atTop 2,
    log_budget_limit.eventually_ge_atTop (4 / gap)] with width large reach enough data residue shape
  let profile := family.profile data width residue
  change 0 < profile.conductor → profile.conductor ∣ 2 * data.denominator →
    1 ≤ buffer width * (profile.rate * log width)
  intro present divides
  have size : (profile.conductor : ℝ) ≤ 2 * (data.denominator : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by norm_num) shape.denominator_pos) divides
  have twice : 2 * log width ^ (0.04 : ℝ) ≤ log width ^ (0.05 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right reach (rpow_nonneg large.le _)).trans_eq ?_
    rw [← rpow_add large, sub_add_cancel]
  have square : (profile.conductor : ℝ) ^ 2 ≤ 4 * buffer width := by
    have high := size.trans (mul_le_mul_of_nonneg_left shape.height (by norm_num))
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) high 2).trans ?_
    rw [mul_pow, sq (exp _), ← exp_add, ← two_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr twice) (by norm_num)
  have squarePos := pow_pos (Nat.cast_pos (α := ℝ) |>.mpr present) 2
  have lower : gap / (profile.conductor : ℝ) ^ 2 ≤ profile.rate :=
    separation data width residue present
  have ratePos := (div_pos positive squarePos).trans_le lower
  have scaled := ((div_le_iff₀ squarePos).mp lower).trans
    (mul_le_mul_of_nonneg_left square ratePos.le)
  have total := ((div_le_iff₀ positive).mp enough).trans
    (mul_le_mul_of_nonneg_left scaled (log_natCast_nonneg width))
  calc
    1 = 4 / (4 : ℝ) := by norm_num
    _ ≤ log width * (profile.rate * (4 * buffer width)) / 4 :=
      div_le_div_of_nonneg_right total (by norm_num)
    _ = buffer width * (profile.rate * log width) := by ring

end Jacobsthal.Page
