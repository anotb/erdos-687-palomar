-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalArgument

@[expose] public section

namespace Jacobsthal.Page

def inPlate (data : EndData) (width : ℕ) (side : Bool) (value tail : ℕ) : Prop :=
  if side then
    data.plateLeft width side value ≤ (tail : ℝ) ∧ (tail : ℝ) < data.plateRight width side value
  else
    data.plateLeft width side value < (tail : ℝ) ∧ (tail : ℝ) ≤ data.plateRight width side value

variable {data : EndData} {width value tail : ℕ} {side : Bool} {residue : ℕ → ℕ}

theorem plate_iff (_positive : 0 < data.denominator) (valPos : 0 < value) :
    inPlate data width side value tail ↔
      0 ≤ data.numerator + oriented side ((value : ℤ) * tail) ∧
        data.numerator + oriented side ((value : ℤ) * tail) < (data.denominator : ℤ) * width := by
  have realPos : 0 < (value : ℝ) := Nat.cast_pos.mpr valPos
  rw [← Int.cast_nonneg_iff (R := ℝ), ← Int.cast_lt (R := ℝ)]
  cases side with
  | false =>
    simp only [inPlate, EndData.plateLeft, EndData.plateRight, oriented, Bool.false_eq_true,
      ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
      div_lt_iff₀ realPos, le_div_iff₀ realPos]
    constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith only [lower, upper]
  | true =>
    simp only [inPlate, EndData.plateLeft, EndData.plateRight, oriented, ↓reduceIte,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, div_le_iff₀ realPos, lt_div_iff₀ realPos]
    constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith only [lower, upper]

private theorem oriented_mod_iff (data : EndData) (side : Bool) (start : ℕ) (amount : ℤ) :
    amount ≡ oriented side (data.signedValue start) [ZMOD data.denominator] ↔
      (data.denominator : ℤ) ∣ data.numerator + oriented side amount := by
  have transfer :
      amount ≡ oriented side (data.signedValue start) [ZMOD data.denominator] ↔
        oriented side amount ≡ data.signedValue start [ZMOD data.denominator] := by
    cases side with
    | false =>
      change amount ≡ -data.signedValue start [ZMOD data.denominator] ↔
        -amount ≡ data.signedValue start [ZMOD data.denominator]
      constructor <;> intro congruent <;> simpa only [neg_neg] using congruent.neg
    | true => rfl
  have zero : data.numerator + data.signedValue start ≡ 0 [ZMOD data.denominator] := by
    rw [EndData.signedValue, add_comm, sub_add_cancel, Int.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  rw [transfer, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun hit => (hit.add_left data.numerator).trans zero,
    fun hit => Int.ModEq.add_left_cancel' data.numerator (hit.trans zero.symm)⟩

theorem point_iff (positive : 0 < data.denominator) (valPos : 0 < value) :
    (inPlate data width side value tail ∧
      (value : ℤ) * tail ≡ oriented side (data.signedValue (base data residue).val)
        [ZMOD data.denominator]) ↔
      ∃ point : ℕ, point < width ∧ data.signedValue point = oriented side ((value : ℤ) * tail) := by
  have denPos : 0 < (data.denominator : ℤ) := by exact_mod_cast positive
  rw [plate_iff positive valPos, oriented_mod_iff]
  constructor
  · rintro ⟨⟨lower, upper⟩, point, identity⟩
    rw [identity] at lower upper
    have nonneg := nonneg_of_mul_nonneg_right lower denPos
    have small := (mul_lt_mul_iff_right₀ denPos).mp upper
    refine ⟨point.toNat, by omega, ?_⟩
    rw [EndData.signedValue, Int.toNat_of_nonneg nonneg, ← identity, add_sub_cancel_left]
  · rintro ⟨point, small, identity⟩
    rw [← identity, EndData.signedValue, add_comm data.numerator, sub_add_cancel]
    exact ⟨⟨mul_nonneg denPos.le (Int.natCast_nonneg _),
      mul_lt_mul_of_pos_left (by exact_mod_cast small) denPos⟩, dvd_mul_right _ _⟩

end Jacobsthal.Page
