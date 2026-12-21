-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalExcursion
public import JacobsthalTerminal

@[expose] public section

open Real

namespace Jacobsthal.Signed.Node

theorem Valid.cost {width : ℕ} {bottom : ℝ} {node : Node}
    (valid : Valid width bottom node) (big : 16 ≤ bottom) :
    pointCost node.height ≤ (bottom / node.height) ^ (1.04 : ℝ) := by
  have positive := valid.height_pos
  have ordered := valid.top_le.trans valid.size
  have fourth : (node.height / 4) ^ 4 ≤ exp node.height := by
    have lower : node.height / 4 ≤ exp (node.height / 4) := by
      linarith [add_one_le_exp (node.height / 4)]
    refine (pow_le_pow_left₀ (by positivity) lower 4).trans_eq ?_
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    pointCost node.height ≤ node.height ^ 2 / (node.height / 4) ^ 4 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) fourth
    _ = (16 / node.height) ^ 2 := by field_simp; ring
    _ ≤ (bottom / node.height) ^ 2 := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right big positive.le) 2
    _ = (bottom / node.height) ^ ((2 : ℕ) : ℝ) := (rpow_natCast _ _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_ge (div_pos valid.bottom_pos positive)
      ((div_le_one positive).mpr ordered) (by norm_num)

theorem Valid.cut_large {width : ℕ} {bottom : ℝ} {node : Node}
    (valid : Valid width bottom node) (big : 16 ≤ bottom) :
    16000 ≤ (width - 1) / node.frame.divisor := by
  have wide : 0 < (width : ℝ) := Nat.cast_pos.mpr valid.width_pos
  have divisorPos : 0 < (node.frame.divisor : ℝ) := Nat.cast_pos.mpr valid.divisor_pos
  have high := big.trans (valid.top_le.trans valid.size)
  have bound : (16000 : ℝ) < (width : ℝ) / node.frame.divisor := by
    calc
      (16000 : ℝ) < 2 ^ 16 := by norm_num
      _ ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 16
      _ = exp 16 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp node.height := exp_le_exp.mpr high
      _ = _ := by rw [valid.height_eq, exp_log (div_pos wide divisorPos)]
  have strict : 16000 * node.frame.divisor < width := by
    exact_mod_cast (lt_div_iff₀ divisorPos).mp bound
  exact (Nat.le_div_iff_mul_le valid.divisor_pos).mpr (by omega)

end Jacobsthal.Signed.Node
