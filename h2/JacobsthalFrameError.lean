-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBalance

@[expose] public section

open Real

namespace Jacobsthal.Signed.Boundary

theorem normalize_count {width : ℕ} {frame : Buchstab.Frame} {height density : ℝ}
    (valid : frame.Valid width) (exactHeight : height = log ((width : ℝ) / frame.divisor))
    (high : 16 ≤ height) (unit : |density| ≤ 1)
    (small : height ^ 2 * exp (-height / 2) ≤ height ^ (-1500 : ℝ))
    (approx : |(count frame (floorLog height) : ℝ) - frame.width * density| ≤
      2 * exp (height / 2) + 2 * frame.width * height ^ (-1700 : ℝ)) :
    |pointCost height * count frame (floorLog height) - height ^ 2 * density| ≤
      7 * height ^ (-1500 : ℝ) := by
  have positive : 0 < height := by linarith
  have widthPos : 0 < width := by
    by_contra! short
    simp [Nat.eq_zero_of_le_zero short] at exactHeight
    linarith
  have divisorPos : 0 < (frame.divisor : ℝ) :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt valid.reduced)
  have scale : exp height = (width : ℝ) / frame.divisor := by
    rw [exactHeight, exp_log (by positivity)]
  have upper : (frame.width : ℝ) ≤ exp height + 1 := by
    rw [scale]
    refine (Nat.cast_le (α := ℝ) |>.mpr (valid.width_bounds widthPos).2).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) divisorPos.le)) le_rfl
  have lower : exp height ≤ (frame.width : ℝ) + 1 := by
    rw [scale, div_le_iff₀ divisorPos]
    have outside : width ≤ frame.origin + frame.divisor * frame.width :=
      le_of_not_gt ((valid.fits frame.width).not.mp (lt_irrefl _))
    have bound : width ≤ (frame.width + 1) * frame.divisor := by
      rw [Nat.succ_mul, Nat.mul_comm frame.width]
      exact outside.trans (by linarith [valid.reduced])
    exact_mod_cast bound
  have rounded : |(frame.width : ℝ) * density - exp height * density| ≤ 1 := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) unit).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  have raw : |(count frame (floorLog height) : ℝ) - exp height * density| ≤
      3 * exp (height / 2) + 4 * exp height * height ^ (-1700 : ℝ) := by
    refine (abs_sub_le _ _ _).trans ((add_le_add approx rounded).trans ?_)
    have generous : (frame.width : ℝ) ≤ 2 * exp height := by
      linarith [one_le_exp_iff.mpr positive.le]
    have allowance := mul_le_mul_of_nonneg_right generous (rpow_nonneg positive.le (-1700))
    linarith only [allowance, one_le_exp_iff.mpr (by positivity : 0 ≤ height / 2)]
  have pay : pointCost height * exp height = height ^ 2 := div_mul_cancel₀ _ (exp_pos _).ne'
  have half : pointCost height * exp (height / 2) ≤ height ^ (-1500 : ℝ) := by
    rw [pointCost, div_mul_eq_mul_div, mul_div_assoc, ← exp_sub,
      show height / 2 - height = -height / 2 by ring]
    exact small
  have power : height ^ 2 * height ^ (-1700 : ℝ) ≤ height ^ (-1500 : ℝ) := by
    rw [← rpow_two, ← rpow_add positive]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have cost : 0 ≤ pointCost height := by unfold pointCost; positivity
  calc
    _ = |pointCost height * ((count frame (floorLog height) : ℝ) - exp height * density)| := by
      rw [mul_sub, ← mul_assoc, pay]
    _ ≤ pointCost height * (3 * exp (height / 2) + 4 * exp height * height ^ (-1700 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg cost]
      exact mul_le_mul_of_nonneg_left raw cost
    _ = 3 * (pointCost height * exp (height / 2)) + 4 * (height ^ 2 * height ^ (-1700 : ℝ)) := by
      rw [← pay]
      ring
    _ ≤ _ := by linarith only [half, power]

end Jacobsthal.Signed.Boundary
