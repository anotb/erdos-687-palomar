-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSlopeError

@[expose] public section

open Real

namespace Jacobsthal.Page

theorem absorb_block {actual target localTarget mass scale delta loss charge allowance : ℝ}
    (nonneg : 0 ≤ delta) (small : delta ≤ 1 / 2) (pos : 0 < scale)
    (massLe : mass ≤ allowance) (targetLe : target ≤ 2 * mass)
    (lossPos : 0 ≤ loss) (bound : |actual - localTarget| ≤ delta * actual + charge)
    (near : |localTarget - scale * target| ≤ scale * loss * mass)
    {fee : ℝ} (payment : charge / scale ≤ fee * allowance) :
    |actual / scale - target| ≤ (4 * delta + 2 * loss + 2 * fee) * allowance := by
  have normalized : |actual / scale - target| ≤
      delta * (actual / scale) + charge / scale + loss * mass := by
    have identity : actual / scale - target = (actual - scale * target) / scale := by
      rw [sub_div, mul_div_cancel_left₀ _ pos.ne']
    rw [identity, abs_div, abs_of_pos pos]
    refine (div_le_div_of_nonneg_right ((abs_sub_le actual localTarget (scale * target)).trans
      (add_le_add bound near)) pos.le).trans_eq ?_
    rw [add_div, add_div, mul_div_assoc delta, mul_assoc scale loss mass,
      mul_div_cancel_left₀ _ pos.ne']
  have upper : actual / scale ≤ |actual / scale - target| + 2 * allowance := by
    linarith only [le_abs_self (actual / scale - target), targetLe, massLe]
  have price := mul_le_mul_of_nonneg_left upper nonneg
  have half := mul_le_mul_of_nonneg_right small (abs_nonneg (actual / scale - target))
  have losses := mul_le_mul_of_nonneg_left massLe lossPos
  linear_combination 2 * normalized + 2 * price + 2 * half + 2 * losses + 2 * payment

theorem near_ordinary {level tick rate frac mass coef delta : ℝ} (positive : 0 < level)
    (inside : level / 2 ≤ tick) (nonneg : 0 ≤ rate) (fracPos : 0 ≤ frac)
    (fracLe : frac ≤ 1) (massPos : 0 ≤ mass) (coefLe : |coef| ≤ 1)
    (close : |tick - level| ≤ delta * level) :
    |frac * mass * (1 - coef * exp (-rate * tick)) -
      frac * mass * (1 - coef * exp (-rate * level))| ≤ 2 * delta * mass := by
  have difference : |exp (-rate * tick) - exp (-rate * level)| ≤ 2 * delta := by
    refine (slope_absolute positive inside nonneg).trans ((div_le_iff₀ positive).mpr ?_)
    linarith only [close]
  have weight : frac * mass * |coef| ≤ mass :=
    (mul_le_of_le_one_right (mul_nonneg fracPos massPos) coefLe).trans
      (mul_le_of_le_one_left massPos fracLe)
  calc
    _ = |frac * mass * coef * (exp (-rate * level) - exp (-rate * tick))| := by
      congr 1
      ring
    _ = frac * mass * |coef| * |exp (-rate * tick) - exp (-rate * level)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg fracPos massPos), abs_sub_comm]
    _ ≤ mass * (2 * delta) := mul_le_mul weight difference (abs_nonneg _) massPos
    _ = _ := mul_comm _ _

theorem near_positive {level tick rate frac mass delta : ℝ} (positive : 0 < level)
    (inside : level / 2 ≤ tick) (upper : tick ≤ 2 * level) (nonneg : 0 ≤ rate)
    (fracPos : 0 ≤ frac) (fracLe : frac ≤ 1) (massPos : 0 ≤ mass)
    (close : |tick - level| ≤ delta * level) :
    |frac * mass * (1 - exp (-rate * tick)) - (rate * level) * (frac * mass)| ≤
      (rate * level) * (delta + 4 * (rate * level)) * mass := by
  have tickPos := (half_pos positive).le.trans inside
  have square := pow_le_pow_left₀ (mul_nonneg nonneg tickPos)
    (mul_le_mul_of_nonneg_left upper nonneg) 2
  have difference : |(1 - exp (-rate * tick)) - rate * level| ≤
      rate * level * (delta + 4 * (rate * level)) := by
    refine (slope_relative positive inside nonneg).trans
      ((add_le_add (mul_le_mul_of_nonneg_left close nonneg) square).trans_eq ?_)
    ring
  rw [mul_comm (rate * level) (frac * mass), ← mul_sub, abs_mul,
    abs_of_nonneg (mul_nonneg fracPos massPos)]
  exact (mul_le_mul (mul_le_of_le_one_left massPos fracLe) difference (abs_nonneg _) massPos).trans_eq
    (mul_comm _ _)

end Jacobsthal.Page
