-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCommonPaths

@[expose] public section

open Real Finset Filter
open scoped Classical

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

private theorem skip_charge {width : ℕ} {bottom upper tick : ℝ} {node : Node}
    (valid : Valid width bottom node) (big : 16 ≤ bottom) (low : 0.25 ≤ upper)
    (large : 1 ≤ tick) (skipped : upper * log (cutWidth width node) < tick) :
    1 ≤ 10 * (tick / log width) * (log width / node.height) ^ (1.04 : ℝ) := by
  let child := cutWidth width node
  have size : 16000 ≤ child := valid.cut_large big
  have one : (1 : ℝ) ≤ child := Nat.one_le_cast.mpr (by omega)
  have childPos := zero_lt_one.trans_le one
  have widthPos : (0 : ℝ) < width := Nat.cast_pos.mpr valid.width_pos
  have divisorPos : (0 : ℝ) < node.frame.divisor := Nat.cast_pos.mpr valid.divisor_pos
  have next : width - 1 < (child + 1) * node.frame.divisor :=
    (Nat.div_lt_iff_lt_mul valid.divisor_pos).mp (Nat.lt_succ_self child)
  have cover : width ≤ (child + 1) * node.frame.divisor := by omega
  have upperBound : (width : ℝ) / node.frame.divisor ≤ (child : ℝ) * 2 := by
    refine ((div_le_iff₀ divisorPos).mpr
      (by exact_mod_cast cover : (width : ℝ) ≤ (child + 1 : ℝ) * node.frame.divisor)).trans ?_
    linarith only [one]
  have rounded := log_le_log (div_pos widthPos divisorPos) upperBound
  rw [← valid.height_eq, log_mul childPos.ne' (by norm_num)] at rounded
  change upper * log child < tick at skipped
  have short : node.height ≤ 10 * tick := by
    linarith only [rounded, skipped, large, log_two_lt_d9,
      mul_le_mul_of_nonneg_right low (log_nonneg one)]
  have height := valid.height_pos
  have high := height.trans_le valid.height_le
  have tickPos := zero_lt_one.trans_le large
  calc
    1 ≤ 10 * (tick / log width) * (log width / node.height) := by
      rw [← mul_div_assoc 10 tick, div_mul_div_cancel₀ high.ne', one_le_div height]
      exact short
    _ ≤ _ := mul_le_mul_of_nonneg_left (self_le_rpow_of_one_le
      ((one_le_div height).mpr valid.height_le) (by norm_num)) (by positivity)

theorem skip_bound {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    ∀ᶠ width : ℕ in atTop, ∀ base : ℝ, 1 ≤ base → 16 ≤ coeff * base → base ≤ log width →
      ∀ table, ∀ positive : 0 < returnMass (relativeCut coeff base width) width table,
      ∀ upper tick : ℝ, 0.25 ≤ upper → 1 ≤ tick →
        (returnLaw positive).prob (fun index =>
          upper * log (cutWidth width (endpoint index)) < tick) *
          returnMass (relativeCut coeff base width) width table ≤ 2000000000 * (tick / log width) := by
  filter_upwards [discrete_moment pos] with width bound base large big active table positive
    upper tick low tall
  obtain ⟨lower, cover, fits⟩ := relative_bounds pos third large active
  have enough := big.trans cover
  have above := (mul_pos pos (zero_lt_one.trans_le large)).trans_le cover
  have high := zero_lt_one.trans_le (large.trans active)
  have tickPos := zero_lt_one.trans_le tall
  have scale : 0 ≤ 10 * (tick / log width) := by positivity
  have moment := (bound _ lower fits table).1
  rw [total_sum] at moment
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left moment scale).trans_eq (by ring))
  rw [Paths.Law.prob, sum_mul, mul_sum]
  refine sum_le_sum fun index _ => ?_
  have valid : Valid width (relativeCut coeff base width) (endpoint index) :=
    ((valid_root table above fits).leaf (List.get_mem _ index)).1
  rw [mul_left_comm (10 * (tick / log width)) (density width (endpoint index))]
  split
  · rename_i skipped
    simp only [returnLaw, div_mul_cancel₀ _ positive.ne']
    exact le_mul_of_one_le_right (density_nonneg _ _) (skip_charge valid enough low tall skipped)
  · rw [zero_mul]
    exact mul_nonneg (density_nonneg _ _) (mul_nonneg scale
      (rpow_nonneg (div_nonneg high.le valid.height_pos.le) _))

end Jacobsthal.Signed.Boundary
