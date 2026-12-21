-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCurvePaths

@[expose] public section

open Real Filter

noncomputable section

namespace Jacobsthal.Grid

open Denominator Signed.Boundary

def stepAt (root : ℕ) := expFloor (0.35 * log root)

def rowsAt (root : ℕ) := expFloor (0.7 * log root)

def limitAt (root : ℕ) := expFloor (targetHeight root)

theorem grid_scale : ∀ᶠ root : ℕ in atTop,
    0 < stepAt root ∧ root < rowsAt root * stepAt root ∧ 1 ≤ log root ∧
    (stepAt root : ℝ) ≤ exp (0.35 * log root) ∧
    (rowsAt root : ℝ) ≤ exp (0.7 * log root) ∧
    (limitAt root : ℝ) ≤ exp (0.01 * log root) ∧
    exp (0.025 * log (log root)) ≤ 0.01 * log root := by
  have grows : Tendsto (fun root : ℕ => log root) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have levels : Tendsto (fun root : ℕ => log (log root)) atTop atTop :=
    tendsto_log_atTop.comp grows
  filter_upwards [eventually_gt_atTop 0, grows.eventually_ge_atTop 100,
    levels.eventually_ge_atTop 200] with root positive large high
  have logPos : 0 < log root := by linarith only [large]
  obtain ⟨stepPos, stepLow, _, _⟩ :=
    expFloor_bounds (show 0 ≤ 0.35 * log root by positivity)
  obtain ⟨rowsPos, rowsLow, _, _⟩ :=
    expFloor_bounds (show 0 ≤ 0.7 * log root by positivity)
  have cover : (root : ℝ) < (rowsAt root : ℝ) * stepAt root := by
    have first : 0 < (rowsAt root : ℝ) := Nat.cast_pos.mpr rowsPos
    have second : 0 < (stepAt root : ℝ) := Nat.cast_pos.mpr stepPos
    apply (log_lt_log_iff (Nat.cast_pos.mpr positive) (mul_pos first second)).mp
    rw [log_mul first.ne' second.ne']
    unfold rowsAt stepAt
    linarith only [large, rowsLow, stepLow]
  have factor : 100 ≤ exp (0.975 * log (log root)) := by
    linarith only [high, add_one_le_exp (0.975 * log (log root))]
  have budget : exp (0.025 * log (log root)) ≤ 0.01 * log root := by
    have product := mul_le_mul_of_nonneg_left factor (exp_pos (0.025 * log (log root))).le
    rw [← exp_add, show 0.025 * log (log root) + 0.975 * log (log root) =
      log (log root) by ring, exp_log logPos] at product
    linarith only [product]
  refine ⟨stepPos, by exact_mod_cast cover, by linarith only [large],
    Nat.floor_le (exp_pos _).le, Nat.floor_le (exp_pos _).le, ?_, budget⟩
  have small : targetHeight root ≤ 0.01 * log root := by
    rw [targetHeight, rpow_def_of_pos logPos, mul_comm]
    exact (exp_le_exp.mpr (by linarith only [high])).trans budget
  exact (Nat.floor_le (exp_pos (targetHeight root)).le).trans (exp_le_exp.mpr small)

end Jacobsthal.Grid
