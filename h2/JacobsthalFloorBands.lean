-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSieve

@[expose] public section

open Real

namespace Jacobsthal.Denominator

noncomputable def expFloor (height : ℝ) := ⌊exp height⌋₊

theorem expFloor_iff {value : ℕ} (positive : 0 < value) (height : ℝ) :
    value ≤ expFloor height ↔ log value ≤ height := by
  rw [expFloor, Nat.le_floor_iff (exp_pos _).le, log_le_iff_le_exp (Nat.cast_pos.mpr positive)]

theorem expFloor_bounds {height : ℝ} (positive : 0 ≤ height) :
    0 < expFloor height ∧ height - 1 ≤ log (expFloor height) ∧ log (expFloor height) ≤ height ∧
      height ≤ log ((expFloor height : ℝ) + 1) := by
  have pos : 0 < expFloor height := Nat.floor_pos.mpr (one_le_exp_iff.mpr positive)
  have one : 1 ≤ (expFloor height : ℝ) := Nat.one_le_cast.mpr pos
  have next : exp height ≤ (expFloor height : ℝ) + 1 := (Nat.lt_floor_add_one (exp height)).le
  have twice : exp height ≤ 2 * (expFloor height : ℝ) := by linarith
  have bound : height ≤ log (2 * (expFloor height : ℝ)) :=
    (le_log_iff_exp_le (by positivity)).mpr twice
  rw [log_mul (by norm_num) (by positivity)] at bound
  refine ⟨pos, ?_, (expFloor_iff pos height).mp le_rfl, (le_log_iff_exp_le (by positivity)).mpr next⟩
  linarith only [bound, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end Jacobsthal.Denominator
