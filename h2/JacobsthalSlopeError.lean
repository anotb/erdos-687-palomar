-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSlope
public import JacobsthalPrimeWindow

@[expose] public section

open Real

namespace Jacobsthal.Page

private theorem slope_side {level first last rate : ℝ} (positive : 0 < level)
    (inside : level / 2 ≤ first) (nonneg : 0 ≤ rate) :
    exp (-rate * first) - exp (-rate * last) ≤ 2 * |last - first| / level := by
  have estimate := (mul_exp_neg_le_exp_neg_one (rate * first)).trans
    (exp_le_one_iff.mpr (by norm_num))
  rw [← neg_mul] at estimate
  have bound : rate * level * exp (-rate * first) ≤ 2 := by
    calc
      _ ≤ rate * (2 * first) * exp (-rate * first) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith only [inside]) nonneg) (exp_pos _).le
      _ = 2 * (rate * first * exp (-rate * first)) := by ring
      _ ≤ 2 := by linarith only [estimate]
  have step : 1 - exp (-(rate * (last - first))) ≤ rate * |last - first| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) nonneg)
    linarith only [add_one_le_exp (-(rate * (last - first)))]
  have identity : exp (-rate * first) - exp (-rate * last) =
      (1 - exp (-(rate * (last - first)))) * exp (-rate * first) := by
    rw [sub_mul, one_mul, ← exp_add,
      show -(rate * (last - first)) + -rate * first = -rate * last by ring]
  rw [identity, le_div_iff₀ positive]
  calc
    _ ≤ rate * |last - first| * exp (-rate * first) * level :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right step (exp_pos _).le) positive.le
    _ = rate * level * exp (-rate * first) * |last - first| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (abs_nonneg _)

theorem slope_absolute {level tick rate : ℝ} (positive : 0 < level)
    (inside : level / 2 ≤ tick) (nonneg : 0 ≤ rate) :
    |exp (-rate * tick) - exp (-rate * level)| ≤ 2 * |tick - level| / level := by
  have direct := slope_side (last := level) positive inside nonneg
  have reverse := slope_side (first := level) (last := tick) positive
    (by linarith only [positive]) nonneg
  rw [abs_sub_comm level tick] at direct
  exact abs_le.mpr ⟨by linarith only [reverse], direct⟩

private theorem quadratic_error {amount : ℝ} (nonneg : 0 ≤ amount) :
    |1 - exp (-amount) - amount| ≤ amount ^ 2 := by
  have upper := mul_le_mul_of_nonneg_right (add_one_le_exp amount) (exp_pos (-amount)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at upper
  have lower := add_one_le_exp (-amount)
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith only [upper, mul_le_mul_of_nonneg_left lower nonneg]
  · linarith only [lower, sq_nonneg amount]

theorem slope_relative {level tick rate : ℝ} (positive : 0 < level)
    (inside : level / 2 ≤ tick) (nonneg : 0 ≤ rate) :
    |(1 - exp (-rate * tick)) - rate * level| ≤ rate * |tick - level| + (rate * tick) ^ 2 := by
  have valid : 0 ≤ tick := (half_pos positive).le.trans inside
  rw [neg_mul, add_comm]
  refine (abs_sub_le _ (rate * tick) _).trans (add_le_add
    (quadratic_error (mul_nonneg nonneg valid)) ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg nonneg]

theorem window_log_close {width : ℕ} {middle : ℝ} (high : 16 ≤ log width)
    (below : floorPoint width ≤ middle) (above : middle ≤ cap width) :
    |log middle - log width| ≤ 4 * log width ^ (0.35 : ℝ) := by
  have one : 1 ≤ log width := by linarith only [high]
  have positive := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp
    (zero_lt_one.trans_le one))
  have floorPos : 0 < floorPoint width := mul_pos positive (exp_pos _)
  have lower := log_le_log floorPos below
  have upper := log_le_log (floorPos.trans_le below) above
  rw [floorPoint, log_mul positive.ne' (exp_pos _).ne', log_exp] at lower
  rw [cap, log_mul positive.ne' (exp_pos _).ne', log_exp] at upper
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [lower, rpow_nonneg (zero_le_one.trans one) (0.35 : ℝ)]
  · linarith only [upper,
      rpow_le_rpow_of_exponent_le one (by norm_num : (0.04 : ℝ) ≤ 0.35)]

end Jacobsthal.Page
