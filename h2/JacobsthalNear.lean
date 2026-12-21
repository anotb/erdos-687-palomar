-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalTerminal

@[expose] public section

open Real

namespace Jacobsthal.Signed

open Buchstab

theorem near_bound {width : ℕ} {frame : Buchstab.Frame} {height top : ℝ}
    (profile : Profile) (upper : Bool) (valid : frame.Valid width)
    (height_eq : height = log ((width : ℝ) / frame.divisor)) (big : 16 ≤ height)
    (topPos : 0 < top) (near : height ≤ 2 * top)
    (flat : ∀ state : ℝ, state ≤ 3 → profile true state = 2)
    (flatNeg : ∀ state : ℝ, state ≤ 2 → profile false state = 0) :
    -pointCost height ≤ defect profile upper frame height top := by
  have costPos : 0 ≤ pointCost height := div_nonneg (sq_nonneg _) (exp_pos _).le
  have state := (div_le_iff₀ topPos).mpr near
  cases upper with
  | false =>
    simp only [defect, polarity, model, Bool.false_eq_true, ite_false, flatNeg _ state,
      mul_zero, zero_sub, neg_mul, one_mul, neg_neg]
    exact le_trans (neg_nonpos.mpr costPos) (mul_nonneg costPos (Nat.cast_nonneg _))
  | true =>
    let cut := (width - 1) / frame.divisor
    let reduced := Frame.root cut frame.residue
    have divisorPos : 0 < frame.divisor := (Nat.zero_le _).trans_lt valid.reduced
    have positive : 0 < width := by
      by_contra! failure
      rw [Nat.eq_zero_of_le_zero failure, Nat.cast_zero, zero_div, log_zero] at height_eq
      linarith
    have divisorReal : 0 < (frame.divisor : ℝ) := by exact_mod_cast divisorPos
    have wide : (16000 : ℝ) < (width : ℝ) / frame.divisor := by
      calc
        (16000 : ℝ) < 2 ^ 16 := by norm_num
        _ ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 16
        _ = exp 16 := by rw [← exp_nat_mul]; norm_num
        _ ≤ exp height := exp_le_exp.mpr big
        _ = _ := by rw [height_eq, exp_log (div_pos (Nat.cast_pos.mpr positive) divisorReal)]
    have large : 16000 ≤ cut := by
      have strict : 16000 * frame.divisor < width := by
        exact_mod_cast (lt_div_iff₀ divisorReal).mp wide
      exact (Nat.le_div_iff_mul_le divisorPos).mpr (by omega)
    have cutPos : (0 : ℝ) < cut := by exact_mod_cast (show 0 < cut by omega)
    have cutLe : (cut : ℝ) ≤ (width : ℝ) / frame.divisor :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) divisorReal.le)
    have ordered : log cut ≤ height := by rw [height_eq]; exact log_le_log cutPos cutLe
    have cutLog : 2 ≤ log cut := by
      apply (le_log_iff_exp_le cutPos).mpr
      have square := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 2
      rw [sq (exp _), ← exp_add, one_add_one_eq_two] at square
      linarith [show (16000 : ℝ) ≤ cut by exact_mod_cast large]
    have threshold : √(cut : ℝ) ≤ exp top := by
      rw [Real.sqrt_le_iff, sq, ← exp_add]
      exact ⟨(exp_pos _).le, (log_le_iff_le_exp cutPos).mp (by linarith)⟩
    have flatCut := flat (log cut / top) ((div_le_iff₀ topPos).mpr (by linarith))
    have flatTop := flat (height / top) (state.trans (by norm_num))
    have boundary : 0 ≤ defect profile true reduced (log cut) top :=
      square_boundary profile reduced large threshold flatCut
    have counts : count frame top ≤ count reduced top + 1 :=
      (valid.survivor_bounds positive (le_refl ⌈exp top⌉₊)).2
    have countsReal : (count frame top : ℝ) ≤ (count reduced top : ℝ) + 1 := by exact_mod_cast counts
    have cost := mul_le_mul_of_nonneg_left countsReal costPos
    have monotone := mul_le_mul_of_nonneg_right (pointCost_antitone cutLog ordered)
      (Nat.cast_nonneg (α := ℝ) (count reduced top))
    simp only [defect, polarity, model, flatCut, flatTop, ite_true, one_mul] at boundary ⊢
    linarith only [boundary, ordered, cost, monotone]

end Jacobsthal.Signed
