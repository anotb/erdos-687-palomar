-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCenterPaths

@[expose] public section

open Real Filter Finset

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

theorem mass_ceiling {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    ∀ᶠ width : ℕ in atTop, ∀ base : ℝ, 1 ≤ base → base ≤ log width → ∀ table,
      returnMass (relativeCut coeff base width) width table ≤ 200000000 := by
  filter_upwards [discrete_moment pos] with width bound base large active table
  obtain ⟨lower, cover, fits⟩ := relative_bounds pos third large active
  have above := (mul_pos pos (zero_lt_one.trans_le large)).trans_le cover
  have moment := (bound _ lower fits table).1
  rw [returnMass, total_sum]
  rw [total_sum] at moment
  refine le_trans (sum_le_sum ?_) moment
  intro index _
  have valid : Valid width (relativeCut coeff base width) (endpoint index) :=
    ((valid_root table above fits).leaf (List.get_mem _ index)).1
  exact mul_le_mul_of_nonneg_left (Real.one_le_rpow
    ((one_le_div valid.height_pos).mpr valid.height_le) (by norm_num)) (density_nonneg _ _)

theorem return_atom {width : ℕ} {bottom : ℝ} {table : ℕ → ℕ}
    (above : 0 < bottom) (fits : bottom ≤ log width / 3)
    (positive : 0 < returnMass bottom width table)
    (ceiling : returnMass bottom width table ≤ 200000000) (index : Slots width bottom table) :
    1 / (200000000 * ((endpoint index).frame.divisor : ℝ)) ≤
      (returnLaw positive).weight index := by
  have valid : Valid width bottom (endpoint index) :=
    ((valid_root table above fits).leaf (List.get_mem _ index)).1
  have height := valid.height_pos
  have widthPos := height.trans_le valid.height_le
  have divisor : (0 : ℝ) < (endpoint index).frame.divisor := Nat.cast_pos.mpr valid.divisor_pos
  have ratio := div_pos height widthPos
  have shrink : ((endpoint index).height / log width) ^ 2 ≤ 1 :=
    pow_le_one₀ ratio.le ((div_le_one widthPos).mpr valid.height_le)
  change _ ≤ 1 / (((endpoint index).frame.divisor : ℝ) *
    ((endpoint index).height / log width) ^ 2) / returnMass bottom width table
  rw [div_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    ((mul_le_mul (mul_le_of_le_one_right divisor.le shrink) ceiling positive.le divisor.le).trans_eq
      (mul_comm _ _))

end Jacobsthal.Signed.Boundary
