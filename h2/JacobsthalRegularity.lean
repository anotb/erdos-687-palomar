-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalDifference

@[expose] public section

open Set

namespace Jacobsthal.Signed

theorem diff_close (profile balance : Profile) (upper : Bool) {height top constant : ℝ}
    (big : 16 ≤ height) (topPos : 0 < top) (ordered : top ≤ height) (nonnegative : 0 ≤ constant)
    (deriv : ∀ point ∈ Icc height (height + 1),
      HasDerivWithinAt (fun value => polarity upper * (profile upper (value / top) / value))
        (-(2 * balance upper (point / top) / point ^ 2)) (Icc height (height + 1)) point)
    (base : |balance upper (height / top)| ≤ constant)
    (variation : ∀ point ∈ Icc height (height + 1),
      |balance upper (point / top) - balance upper (height / top)| ≤ constant * (point - height) / top) :
    |diff profile upper height top - balance upper (height / top)| ≤ 10 * constant / top := by
  obtain ⟨point, member, slope⟩ := exists_hasDerivAt_eq_slope
    (fun value => polarity upper * (profile upper (value / top) / value))
    (fun value => -(2 * balance upper (value / top) / value ^ 2))
    (by linarith : height < height + 1)
    (fun value inside => (deriv value inside).continuousWithinAt)
    (fun value inside => (deriv value (Ioo_subset_Icc_self inside)).hasDerivAt
      (Icc_mem_nhds inside.1 inside.2))
  rw [add_sub_cancel_left, div_one] at slope
  have identity : diff profile upper height top =
      (height / point) ^ 2 * balance upper (point / top) := by
    unfold diff
    rw [div_pow]
    linear_combination height ^ 2 / 2 * slope
  have heightPos := topPos.trans_le ordered
  have pointPos := heightPos.trans member.1
  have ratio : (height / point) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg heightPos.le pointPos.le) ((div_le_one pointPos).mpr member.1.le)
  have loss : 1 - (height / point) ^ 2 ≤ 3 / height := by
    calc
      _ = (point - height) * (point + height) / point ^ 2 := by field_simp; ring
      _ ≤ 1 * (3 * height) / height ^ 2 := by
        have gap : point - height ≤ 1 := by linarith [member.2]
        have size : point + height ≤ 3 * height := by linarith [member.2]
        gcongr
        exact member.1.le
      _ = _ := by field_simp
  have change := (variation point (Ioo_subset_Icc_self member)).trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right nonnegative (by linarith [member.2])) topPos.le)
  rw [identity]
  refine (abs_sub_le _ ((height / point) ^ 2 * balance upper (height / top)) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm (_ * balance upper (height / top)),
    ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ratio)]
  have first := (mul_le_of_le_one_left (abs_nonneg _) ratio).trans change
  have second := mul_le_mul (loss.trans (div_le_div_of_nonneg_left (by norm_num) topPos ordered))
    base (abs_nonneg _) (by positivity)
  refine (add_le_add first second).trans ?_
  rw [div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [nonnegative]) topPos.le

end Jacobsthal.Signed
