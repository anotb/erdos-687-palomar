-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLinePaths

@[expose] public section

open Real Filter
open scoped Topology

noncomputable section

namespace Jacobsthal.Grid

open Denominator

def gapSpan (root : ℕ) := expFloor (2 * exp (0.03 * log (log root)))

def gapCost (constant : ℝ) (root : ℕ) :=
  exp (exp (0.03 * log (log root))) * (constant * log root ^ 2 *
    (1 / (root : ℝ) ^ (0.9 : ℝ) + (1 + log (root + 1 : ℕ)) / gapSpan root))

private theorem gap_growth {height : ℝ} (high : 1 ≤ height) (large : 20000 ≤ log height) :
    exp (exp (0.03 * log height)) * height ^ 4 ≤ exp (2 * exp (0.03 * log height) - 1) ∧
    2 * exp (0.03 * log height) - 1 ≤ height * 0.9 := by
  have positive : 0 < height := zero_lt_one.trans_le high
  have logNonneg := log_nonneg high
  have lower : 5 * log height ≤ exp (0.03 * log height) := by
    have growth := Real.pow_div_factorial_le_exp (0.03 * log height) (by positivity) 2
    norm_num [Nat.factorial] at growth
    nlinarith only [growth, large, mul_le_mul_of_nonneg_right large logNonneg]
  have upper : 3 * exp (0.03 * log height) ≤ height := by
    have factor : 3 ≤ exp (0.97 * log height) := by
      linarith only [large, add_one_le_exp (0.97 * log height)]
    refine (mul_le_mul_of_nonneg_right factor (exp_pos _).le).trans_eq ?_
    rw [← exp_add, show 0.97 * log height + 0.03 * log height = log height by ring,
      exp_log positive]
  constructor
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_exp, log_pow]
    push_cast
    linarith only [lower, large]
  · linarith only [upper, high]

private theorem gap_fractions {constant height weight floor span numerator : ℝ}
    (pos : 0 < constant) (high : 1 ≤ height) (positive : 0 < weight)
    (first : weight * height ^ 4 ≤ floor) (second : weight * height ^ 4 ≤ span)
    (small : numerator ≤ 3 * height) :
    weight * (constant * height ^ 2 * (1 / floor + numerator / span)) ≤
      4 * constant / height := by
  have heightPos : 0 < height := zero_lt_one.trans_le high
  have common : 0 < weight * height ^ 4 := by positivity
  have firstBound : 1 / floor ≤ height / (weight * height ^ 4) :=
    (one_div_le_one_div_of_le common first).trans (div_le_div_of_nonneg_right high common.le)
  have secondBound : numerator / span ≤ 3 * height / (weight * height ^ 4) :=
    (div_le_div_of_nonneg_right small (common.le.trans second)).trans
      (div_le_div_of_nonneg_left (by positivity) common second)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add firstBound secondBound)
    (show 0 ≤ constant * height ^ 2 by positivity)) positive.le).trans_eq ?_
  rw [← add_div]
  field_simp
  ring

theorem gap_limit (constant : ℝ) (pos : 0 < constant) : Tendsto (gapCost constant) atTop (𝓝 0) := by
  have small : Tendsto (fun root : ℕ => 4 * constant / log root) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_budget_limit
  refine squeeze_zero' (Eventually.of_forall fun root => ?_) ?_ small
  · have next : 0 ≤ log (root + 1 : ℕ) := log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos root))
    unfold gapCost
    positivity
  filter_upwards [log_budget_limit.eventually_ge_atTop 1,
    loglog_budget_limit.eventually_ge_atTop 20000] with root high large
  have logPos : 0 < log root := zero_lt_one.trans_le high
  have above := (log_pos_iff (Nat.cast_nonneg root)).mp logPos
  have rootPos := zero_lt_one.trans above
  obtain ⟨common, upper⟩ := gap_growth high large
  unfold gapCost
  refine gap_fractions pos high (exp_pos _) ?_ ?_ ?_
  · rw [rpow_def_of_pos rootPos]
    exact common.trans (exp_le_exp.mpr upper)
  · obtain ⟨spanPos, spanLow, _, _⟩ :=
      expFloor_bounds (show 0 ≤ 2 * exp (0.03 * log (log root)) by positivity)
    exact common.trans ((le_log_iff_exp_le (Nat.cast_pos.mpr spanPos)).mp spanLow)
  · have next : ((root + 1 : ℕ) : ℝ) ≤ 2 * (root : ℝ) := by
      push_cast
      linarith only [above]
    have bound := log_le_log (by positivity) next
    rw [log_mul (by norm_num) rootPos.ne'] at bound
    linarith only [bound, high, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end Jacobsthal.Grid
