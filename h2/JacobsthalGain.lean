-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPanel

@[expose] public section

open Real

namespace Jacobsthal.Signed.Boundary

theorem point_gain {span length amount target count : ℝ} (pos : 0 < span)
    (rangeLow : span / 2 ≤ length) (rangeHigh : length ≤ span) (big : 10 ≤ log span)
    (small : 0 ≤ target) (tiny : target ≤ log span / 10)
    (lower : log span / 2 + 0.4 * target ≤ amount) (upper : amount ≤ log span / 2 + target) :
    span * (0.1 * target - max 0 (log length * (2 - count * log length / length))) ≤
      amount ^ 2 * count - amount * length := by
  have lengthPos : 0 < length := lt_of_lt_of_le (by positivity) rangeLow
  have logLow := log_le_log (by positivity) rangeLow
  rw [log_div pos.ne' (by norm_num)] at logLow
  have logHigh := log_le_log lengthPos rangeHigh
  have step := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have logPos : 0 < log length := by linarith
  let ratio := amount / log length
  have ratioLow : 0.5 ≤ ratio := (le_div_iff₀ logPos).mpr (by linarith)
  have ratioHigh : ratio ≤ 1 := (div_le_iff₀ logPos).mpr (by linarith)
  have ratioNonneg : 0 ≤ ratio := by linarith only [ratioLow]
  have gain : 0.4 * target ≤ ratio * (2 * amount - log length) := by
    have margin : 0.8 * target ≤ 2 * amount - log length := by linarith only [lower, logHigh]
    linarith only [mul_le_mul ratioLow margin (by positivity) ratioNonneg]
  let penalty := max 0 (log length * (2 - count * log length / length))
  have penaltyPos : 0 ≤ penalty := le_max_left _ _
  have loss : ratio ^ 2 * (log length * (2 - count * log length / length)) ≤ penalty := by
    have bounded : ratio ^ 2 ≤ 1 := by
      rw [sq]
      exact (mul_le_of_le_one_right ratioNonneg ratioHigh).trans ratioHigh
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sq_nonneg ratio)).trans
      (mul_le_of_le_one_left penaltyPos bounded)
  calc
    _ ≤ length * (0.4 * target - penalty) := by
      change span * (0.1 * target - penalty) ≤ _
      linarith only [mul_le_mul_of_nonneg_right rangeLow small,
        mul_le_mul_of_nonneg_right rangeHigh penaltyPos, mul_nonneg pos.le small]
    _ ≤ length * (ratio * (2 * amount - log length) -
        ratio ^ 2 * (log length * (2 - count * log length / length))) :=
      mul_le_mul_of_nonneg_left (sub_le_sub gain loss) lengthPos.le
    _ = _ := by
      unfold ratio
      field_simp
      ring

end Jacobsthal.Signed.Boundary
