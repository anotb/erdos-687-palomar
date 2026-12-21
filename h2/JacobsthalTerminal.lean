-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSigned

@[expose] public section

open Real

namespace Jacobsthal.Signed

open Buchstab

theorem pointCost_antitone {lower upper : ℝ} (large : 2 ≤ lower) (ordered : lower ≤ upper) :
    pointCost upper ≤ pointCost lower := by
  have lowerPos : 0 ≤ lower := by linarith
  have base : upper ≤ lower * exp ((upper - lower) / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) lowerPos)
    nlinarith [mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr ordered)]
  unfold pointCost
  rw [div_le_div_iff₀ (exp_pos _) (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lowerPos.trans ordered) base 2)
    (exp_pos _).le).trans_eq ?_
  rw [mul_pow, sq (exp _), ← exp_add, mul_assoc, ← exp_add]
  ring_nf

theorem terminal_defect (profile : Profile) {frame : Frame} {total cut : ℕ} {height top : ℝ}
    (valid : frame.Valid total) (height_eq : height = log ((total : ℝ) / frame.divisor))
    (cut_eq : cut = (total - 1) / frame.divisor) (large : 16000 ≤ cut)
    (flat : ∀ parameter : ℝ, parameter ≤ 3 → profile true parameter = 2)
    (topPos : 0 < top) (returning : height ≤ 3 * top) :
    defect profile true (Frame.root cut frame.residue) (log cut) (log cut / 3) ≤
      defect profile true frame height top + pointCost height := by
  have cutSmall : cut ≤ total - 1 := cut_eq.trans_le (Nat.div_le_self _ _)
  have totalPos : 0 < total := by omega
  have cutPos : 0 < (cut : ℝ) := by exact_mod_cast (show 0 < cut by omega)
  have cutLe : (cut : ℝ) ≤ (total : ℝ) / frame.divisor := by
    rw [cut_eq]
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _))
  have cutLog : 2 ≤ log cut := by
    have bound : (16000 : ℝ) ≤ cut := by exact_mod_cast large
    have square := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 2
    rw [sq (exp _), ← exp_add, one_add_one_eq_two] at square
    have smaller : exp 2 ≤ cut := by linarith
    simpa only [log_exp] using log_le_log (exp_pos 2) smaller
  have ordered : log cut ≤ height := height_eq.symm ▸ log_le_log cutPos cutLe
  have threshold : log cut / 3 ≤ top := by linarith
  have limits := Nat.ceil_mono (exp_le_exp.mpr threshold)
  have counts : count frame top ≤ count (Frame.root cut frame.residue) (log cut / 3) + 1 := by
    have actual := (valid.survivor_bounds totalPos limits).2
    rw [← cut_eq] at actual
    exact actual
  have lowerPos : 0 < log cut / 3 := by linarith
  have flatCut := flat (log cut / (log cut / 3)) ((div_le_iff₀ lowerPos).mpr (by linarith))
  have flatTop := flat (height / top) ((div_le_iff₀ topPos).mpr returning)
  have pointPos : 0 ≤ pointCost height := div_nonneg (sq_nonneg _) (exp_pos _).le
  have countReal : (count frame top : ℝ) ≤ count (Frame.root cut frame.residue) (log cut / 3) +
      (1 : ℝ) := by exact_mod_cast counts
  have cost := mul_le_mul_of_nonneg_left countReal pointPos
  have monotone := mul_le_mul_of_nonneg_right (pointCost_antitone cutLog ordered)
    (Nat.cast_nonneg (α := ℝ) (count (Frame.root cut frame.residue) (log cut / 3)))
  simp only [defect, polarity, model, flatCut, flatTop, ite_true, one_mul]
  linarith only [ordered, cost, monotone]

end Jacobsthal.Signed
