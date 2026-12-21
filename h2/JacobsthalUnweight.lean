-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEdges
public import JacobsthalWeighted

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def blockWeight (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) :=
  ∑ point ∈ data.block width residue side value, logWeight width (tailAt data value point)

private theorem logWeight_error {width tail : ℕ} (large : 1 ≤ (width : ℝ))
    (high : 16 ≤ log width) (small : (tail : ℝ) ≤ cap width) :
    |logWeight width tail - log width| ≤ 4 * log width ^ (0.35 : ℝ) +
      if (tail : ℝ) ≤ floorPoint width then log width else 0 := by
  have one : 1 ≤ log width := by linarith only [high]
  have nonneg := rpow_nonneg (log_natCast_nonneg width) (0.35 : ℝ)
  by_cases above : floorPoint width < (tail : ℝ)
  · rw [logWeight, ite_eq_left above, ite_eq_right above.not_ge, add_zero, abs_le]
    have positive := zero_lt_one.trans_le large
    have bottom : 0 < floorPoint width := mul_pos positive (exp_pos _)
    have lower := log_le_log bottom above.le
    have upper := log_le_log (bottom.trans above) small
    rw [floorPoint, log_mul positive.ne' (exp_pos _).ne', log_exp] at lower
    rw [cap, log_mul positive.ne' (exp_pos _).ne', log_exp] at upper
    have order := rpow_le_rpow_of_exponent_le one (by norm_num : (0.04 : ℝ) ≤ 0.35)
    constructor <;> linarith only [lower, upper, order, nonneg]
  · rw [logWeight, ite_eq_right above, ite_eq_left (le_of_not_gt above), zero_sub, abs_neg,
      abs_of_nonneg (log_natCast_nonneg width)]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) nonneg)

variable {data : EndData} {width value : ℕ} {residue : ℕ → ℕ} {side : Bool}

theorem unweight (params : data.LayerParams width residue (law data width residue))
    (low : data.low ≤ data.large) (member : value ∈ (law data width residue).samples)
    (upper : data.plateRight width side value ≤ cap width) :
    |blockWeight data width residue side value -
      log width * ((data.block width residue side value).card : ℝ)| ≤
      4 * log width ^ (0.35 : ℝ) * ((data.block width residue side value).card : ℝ) +
        log width * (floorPoint width + 1) := by
  let points := data.block width residue side value
  let early (point : ℕ) := (tailAt data value point : ℝ) ≤ floorPoint width
  have inside : points ⊆ unsieved data width side value := by
    unfold points
    rw [block_eq side params low member]
    exact filter_subset _ _
  have short : ((points.filter early).card : ℝ) ≤ floorPoint width + 1 := by
    have count : (points.filter early).card ≤ (range (⌊floorPoint width⌋₊ + 1)).card := by
      refine card_le_card_of_injOn (tailAt data value) ?_ ?_
      · intro point listed
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp listed).2))
      · intro first firstMem second secondMem same
        exact tail_injective params member side (inside (mem_filter.mp firstMem).1)
          (inside (mem_filter.mp secondMem).1) same
    rw [card_range] at count
    refine (Nat.cast_le (α := ℝ) |>.mpr count).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by unfold floorPoint; positivity)) le_rfl
  have estimate (point : ℕ) (listed : point ∈ points) :
      |logWeight width (tailAt data value point) - log width| ≤
        4 * log width ^ (0.35 : ℝ) + if early point then log width else 0 := by
    have original := inside listed
    have valPos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
    have plate := ((point_iff (residue := residue) params.geometry.denominator_pos valPos).mpr
      ⟨point, mem_range.mp (mem_filter.mp original).1, unsieved_identity member original⟩).1
    have bound : (tailAt data value point : ℝ) ≤ data.plateRight width side value := by
      unfold inPlate at plate
      split at plate
      · exact plate.2.le
      · exact plate.2
    exact logWeight_error params.large params.high (bound.trans upper)
  have constant : (∑ _point ∈ points, log width) = log width * (points.card : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  change |(∑ point ∈ points, logWeight width (tailAt data value point)) -
    log width * (points.card : ℝ)| ≤ _
  rw [← constant, ← sum_sub_distrib]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum estimate)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm (points.card : ℝ), mul_comm ((points.filter early).card : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left short (log_natCast_nonneg width))

end Jacobsthal.Page
