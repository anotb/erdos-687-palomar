-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalHarvest

@[expose] public section

open Real Finset

namespace Jacobsthal.Cartesian

theorem hit_rate {band : Finset ℕ} (score : ℕ → ℝ) {gain : ℝ} (large : 100 ≤ gain)
    (bounded : ∀ prime ∈ band, score prime ≤ exp (gain / 20))
    (total : band.card * exp (-1.1 * gain) ≤ ∑ prime ∈ band, score prime) :
    band.card * exp (-2 * gain) ≤
      ((band.filter (fun prime => exp (-1.2 * gain) ≤ score prime)).card : ℝ) := by
  have upper : (∑ prime ∈ band, score prime) ≤
      (band.filter (fun prime => exp (-1.2 * gain) ≤ score prime)).card * exp (gain / 20) +
        band.card * exp (-1.2 * gain) := by
    calc
      _ ≤ ∑ prime ∈ band, ((if exp (-1.2 * gain) ≤ score prime then (1 : ℝ) else 0) *
          exp (gain / 20) + exp (-1.2 * gain)) := by
        refine sum_le_sum fun prime member => ?_
        split_ifs with hit
        · rw [one_mul]
          exact (bounded prime member).trans (le_add_of_nonneg_right (exp_pos _).le)
        · rw [zero_mul, zero_add]
          exact (lt_of_not_ge hit).le
      _ = _ := by rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul]
  have small : exp (-2 * gain) * exp (gain / 20) ≤ exp (-1.2 * gain) := by
    rw [← exp_add, exp_le_exp]
    linarith
  have twice : exp (-1.2 * gain) * 2 ≤ exp (-1.1 * gain) := by
    refine (mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith
  have room : exp (-2 * gain) * exp (gain / 20) + exp (-1.2 * gain) ≤ exp (-1.1 * gain) := by
    linarith only [small, twice]
  refine le_of_mul_le_mul_right ?_ (exp_pos (gain / 20))
  linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg band.card), total, upper]

end Jacobsthal.Cartesian
