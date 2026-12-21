-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalGridCost

@[expose] public section

open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Grid

open Signed.Boundary

def loss (constant : ℝ) (root : ℕ) :=
  100 * constant * (log root ^ 2 / exp (0.15 * log root))

theorem loss_limit (constant : ℝ) : Tendsto (loss constant) atTop (𝓝 0) := by
  have small := (isLittleO_pow_exp_pos_mul_atTop 2
    (by norm_num : (0 : ℝ) < 0.15)).tendsto_div_nhds_zero
  unfold loss
  simpa only [Function.comp_def, mul_zero] using (small.comp log_budget_limit).const_mul (100 * constant)

theorem loss_bound {root : ℕ} {constant : ℝ} (pos : 0 < constant) (positive : 0 < (root : ℝ))
    (paths : Samples) (unique : Function.Injective paths.value)
    (atoms : ∀ point, (root : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
      paths.law.weight point ≤ constant * log root ^ 2 / paths.value point)
    (place : paths.Space → Point) (horizontal : ∀ point, (place point).1 = paths.value point)
    (bad : Finset Point) (small : (bad.card : ℝ) ≤ 100 * exp (0.75 * log root)) :
    paths.law.prob (fun point => place point ∈ bad) ≤ loss constant root := by
  let missed := univ.filter fun point => place point ∈ bad
  have count : missed.card ≤ bad.card := by
    apply card_le_card_of_injOn place
    · exact fun _ member => (mem_filter.mp member).2
    intro first _ second _ same
    exact unique ((horizontal first).symm.trans ((congrArg Prod.fst same).trans (horizontal second)))
  have lower : 0 < (root : ℝ) ^ (0.9 : ℝ) := Real.rpow_pos_of_pos positive _
  calc
    _ = ∑ point ∈ missed, paths.law.weight point := by
      simp only [Paths.Law.prob, missed, sum_filter]
      exact sum_congr rfl fun point _ => by by_cases present : place point ∈ bad <;> simp [present]
    _ ≤ ∑ _point ∈ missed, constant * log root ^ 2 / (root : ℝ) ^ (0.9 : ℝ) :=
      sum_le_sum fun point _ => (atoms point).2.trans
        (div_le_div_of_nonneg_left (by positivity) lower (atoms point).1)
    _ ≤ 100 * exp (0.75 * log root) * (constant * log root ^ 2 / (root : ℝ) ^ (0.9 : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr count).trans small) (by positivity)
    _ = loss constant root := by
      rw [rpow_def_of_pos positive, loss]
      have equal : exp (log root * 0.9) = exp (0.75 * log root) * exp (0.15 * log root) := by
        rw [← exp_add]
        congr 1
        ring
      rw [equal]
      field_simp

theorem line_count {root count : ℕ} (pos : 0 < log root) (large : 10 ^ 24 ≤ log (log root))
    (few : (count : ℝ) ≤ exp (exp (0.025 * log (log root)))) :
    ((count * (2 * limitAt root) : ℕ) : ℝ) ≤ exp (exp (0.03 * log (log root))) := by
  let ell := log (log root)
  have degree : (limitAt root : ℝ) ≤ exp (exp (0.01 * ell)) := by
    unfold limitAt targetHeight
    rw [rpow_def_of_pos pos, mul_comm]
    exact Nat.floor_le (exp_pos _).le
  have big : 10 ^ 24 ≤ ell := large
  have one : 1 ≤ exp (0.025 * ell) := one_le_exp_iff.mpr (by linarith only [big])
  have lower : exp (0.01 * ell) ≤ exp (0.025 * ell) := exp_le_exp.mpr (by linarith only [big])
  have room : 3 * exp (0.025 * ell) ≤ exp (0.03 * ell) := by
    refine (mul_le_mul_of_nonneg_right (show 3 ≤ exp (0.005 * ell) by
      linarith only [big, add_one_le_exp (0.005 * ell)]) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  push_cast
  refine (mul_le_mul few (mul_le_mul exp_one_gt_two.le degree
    (Nat.cast_nonneg _) (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  change exp (0.025 * ell) + (1 + exp (0.01 * ell)) ≤ exp (0.03 * ell)
  linarith only [one, lower, room]

end Jacobsthal.Grid
