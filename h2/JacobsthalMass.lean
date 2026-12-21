-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCharacter
public import JacobsthalCosts

@[expose] public section

open Filter Real

namespace Jacobsthal.Obstruction

theorem mass_lower (seq : Obstruction) {profiles : ℕ → Character.Profile} {constant : ℝ}
    (positive : 0 < constant) (dominant : ∀ᶠ index in atTop, 1 / 2 < (profiles index).expectation)
    (params : ∀ᶠ index in atTop, 0 < (profiles index).denominator ∧
      ((profiles index).denominator : ℝ) ≤ exp ((log (seq.width index)) ^ (0.04 : ℝ)) ∧
      constant / ((profiles index).conductor : ℝ) ^ 2 ≤ (profiles index).rate) :
    ∀ᶠ index in atTop, exp (99 / 100 * log (seq.width index)) ≤
      (profiles index).rate * (seq.width index : ℝ) := by
  have reduced := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.96 by norm_num)).comp
    seq.log_width_limit
  filter_upwards [dominant, params, seq.width_ge, seq.log_width_limit.eventually_gt_atTop 0,
    seq.log_width_limit.eventually_ge_atTop (-200 * log (constant / 4)),
    reduced.eventually_lt_const (show (0 : ℝ) < 1 / 400 by norm_num)]
    with index above bounds wider high large small
  obtain ⟨denominator_pos, denominator_le, effective⟩ := bounds
  have rate := Character.effective_rate above denominator_pos denominator_le positive.le effective
  have width_pos : 0 < (seq.width index : ℝ) := by
    exact_mod_cast (seq.budget_pos index).trans_le wider
  change log (seq.width index) ^ (-0.96 : ℝ) < 1 / 400 at small
  rw [show (-0.96 : ℝ) = 0.04 - 1 by norm_num, rpow_sub_one high.ne', div_lt_iff₀ high] at small
  refine le_trans ?_ (mul_le_mul_of_nonneg_right rate width_pos.le)
  calc
    _ ≤ exp (log (constant / 4) + -(2 * log (seq.width index) ^ (0.04 : ℝ)) +
        log (seq.width index)) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_add, exp_add, exp_log (by positivity), exp_log width_pos]

end Jacobsthal.Obstruction
