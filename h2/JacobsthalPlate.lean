-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalAnalytic

@[expose] public section

open Real

noncomputable section

namespace Jacobsthal.EndData

def part (data : EndData) (width : ℕ) (side : Bool) : ℝ :=
  let cut := max 0 (min (width : ℝ) ((data.numerator : ℝ) / data.denominator))
  if side then (width : ℝ) - cut else cut

def proportions (data : EndData) (width : ℕ) (side : Bool) : ℝ :=
  if width = 0 then 1 / 2 else data.part width side / width

theorem part_nonneg (data : EndData) (width : ℕ) (side : Bool) : 0 ≤ data.part width side := by
  cases side
  · exact le_max_left _ _
  · exact sub_nonneg.mpr (max_le (Nat.cast_nonneg width) (min_le_left _ _))

theorem proportions_nonneg (data : EndData) (width : ℕ) (side : Bool) :
    0 ≤ data.proportions width side := by
  unfold proportions
  exact ite_nonneg (by norm_num) (div_nonneg (data.part_nonneg width side) (Nat.cast_nonneg _))

theorem proportions_sum (data : EndData) (width : ℕ) :
    ∑ side : Bool, data.proportions width side = 1 := by
  rw [Fintype.sum_bool]
  by_cases zero : width = 0
  · norm_num [proportions, zero]
  have total : data.part width true + data.part width false = width := by simp [part]
  simp only [proportions, zero, ↓reduceIte]
  rw [← add_div, total, div_self (Nat.cast_ne_zero.mpr zero)]

def plateLeft (data : EndData) (width : ℕ) (side : Bool) (value : ℝ) : ℝ :=
  if side then -(data.numerator : ℝ) / value
  else ((data.numerator : ℝ) - data.denominator * (width : ℝ)) / value

def plateRight (data : EndData) (width : ℕ) (side : Bool) (value : ℝ) : ℝ :=
  if side then ((data.denominator : ℝ) * width - data.numerator) / value
  else (data.numerator : ℝ) / value

private theorem clipped_parts (size cross : ℝ) (nonneg : 0 ≤ size) :
    max 0 (size - cross) - max 0 (-cross) = size - max 0 (min size cross) ∧
    max 0 cross - max 0 (cross - size) = max 0 (min size cross) := by
  rcases le_total cross 0 with negative | positive
  · have short := negative.trans nonneg
    rw [min_eq_right short, max_eq_left negative, max_eq_right (sub_nonneg.mpr short),
      max_eq_right (neg_nonneg.mpr negative), max_eq_left (sub_nonpos.mpr short)]
    constructor <;> ring
  rcases le_total cross size with short | long
  · rw [min_eq_right short, max_eq_right positive, max_eq_right (sub_nonneg.mpr short),
      max_eq_left (neg_nonpos.mpr positive), max_eq_left (sub_nonpos.mpr short)]
    constructor <;> ring
  rw [min_eq_left long, max_eq_right nonneg, max_eq_right positive, max_eq_left (sub_nonpos.mpr long),
    max_eq_left (neg_nonpos.mpr positive), max_eq_right (sub_nonneg.mpr long)]
  constructor <;> ring

theorem positive_length (data : EndData) (width : ℕ) (side : Bool) {value : ℝ}
    (denom : 0 < data.denominator) (pos : 0 < value) :
    max 0 (data.plateRight width side value) - max 0 (data.plateLeft width side value) =
      data.part width side * data.denominator / value := by
  have denPos : 0 < (data.denominator : ℝ) := Nat.cast_pos.mpr denom
  have divide (entry : ℝ) : max 0 (entry / value) = max 0 entry / value := by
    simpa only [zero_div] using max_div_div_right pos.le 0 entry
  have cut : max 0 (min ((data.denominator : ℝ) * width) (data.numerator : ℝ)) =
      max 0 (min (width : ℝ) ((data.numerator : ℝ) / data.denominator)) * data.denominator := by
    rw [max_mul_of_nonneg _ _ denPos.le, min_mul_of_nonneg _ _ denPos.le, zero_mul,
      div_mul_cancel₀ _ denPos.ne', mul_comm (width : ℝ)]
  have lengths := clipped_parts ((data.denominator : ℝ) * width) data.numerator (by positivity)
  cases side with
  | false =>
    change max 0 ((data.numerator : ℝ) / value) -
        max 0 (((data.numerator : ℝ) - data.denominator * (width : ℝ)) / value) = _
    rw [divide, divide, ← sub_div, lengths.2]
    exact congrArg (· / value) cut
  | true =>
    change max 0 (((data.denominator : ℝ) * width - data.numerator) / value) -
        max 0 (-(data.numerator : ℝ) / value) = _
    rw [divide, divide, ← sub_div, lengths.1, cut]
    change _ = ((width : ℝ) - max 0 (min (width : ℝ) ((data.numerator : ℝ) / data.denominator))) *
      data.denominator / value
    ring

theorem plate_truncation (data : EndData) (width : ℕ) (side : Bool) {value threshold : ℝ}
    (denom : 0 < data.denominator) (pos : 0 < value) (nonneg : 0 ≤ threshold) :
    |(max threshold (data.plateRight width side value) - max threshold (data.plateLeft width side value)) -
      data.part width side * data.denominator / value| ≤ threshold := by
  have shift (entry : ℝ) : max 0 entry ≤ max threshold entry ∧
      max threshold entry ≤ threshold + max 0 entry :=
    ⟨max_le (nonneg.trans (le_max_left _ _)) (le_max_right _ _),
      max_le (le_add_of_nonneg_right (le_max_left _ _))
        ((le_max_right _ _).trans (le_add_of_nonneg_left nonneg))⟩
  rw [← data.positive_length width side denom pos, abs_le]
  obtain ⟨leftLow, leftHigh⟩ := shift (data.plateLeft width side value)
  obtain ⟨rightLow, rightHigh⟩ := shift (data.plateRight width side value)
  exact ⟨by linarith only [leftHigh, rightLow], by linarith only [leftLow, rightHigh]⟩

theorem plate_error (data : EndData) (width : ℕ) (side : Bool) {value : ℝ}
    (denom : 0 < data.denominator) (pos : 0 < value) :
    |(max (exp (90 / 100 * log width)) (data.plateRight width side value) -
      max (exp (90 / 100 * log width)) (data.plateLeft width side value)) -
      data.part width side * data.denominator / value| ≤ exp (90 / 100 * log width) :=
  data.plate_truncation width side denom pos (exp_pos _).le

theorem plate_error_rpow (data : EndData) (width : ℕ) (side : Bool) {value : ℝ}
    (denom : 0 < data.denominator) (pos : 0 < value) :
    |(max ((width : ℝ) ^ (0.9 : ℝ)) (data.plateRight width side value) -
      max ((width : ℝ) ^ (0.9 : ℝ)) (data.plateLeft width side value)) -
      data.part width side * data.denominator / value| ≤ (width : ℝ) ^ (0.9 : ℝ) :=
  data.plate_truncation width side denom pos (rpow_nonneg (Nat.cast_nonneg _) _)

end Jacobsthal.EndData
