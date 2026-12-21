-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEdges

@[expose] public section

open Real

noncomputable section

namespace Jacobsthal.Page

def span (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) :=
  upperEdge data width side value - lowerEdge data width side value

theorem span_nonneg (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) :
    0 ≤ span data width side value := sub_nonneg.mpr (edge_order ..)

theorem shift_bounds (side : Bool) {value : ℕ} (positive : 0 < value) :
    0 ≤ shift side value ∧ shift side value ≤ 1 := by
  have large : 1 ≤ (value : ℝ) := by exact_mod_cast (show 1 ≤ value from positive)
  cases side
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by change 0 ≤ 1 / (value : ℝ); positivity, one_div_le_one_div_of_le zero_lt_one large
      |>.trans_eq (one_div_one)⟩

theorem span_error (data : EndData) (width : ℕ) (side : Bool) {value : ℕ}
    (positive : 0 < data.denominator) (valPos : 0 < value) :
    |span data width side value - data.part width side * data.denominator / value| ≤
      floorPoint width + 1 := by
  obtain ⟨nonnegative, small⟩ := shift_bounds side valPos
  have bottom : 0 ≤ floorPoint width := by unfold floorPoint; positivity
  have bound := data.plate_truncation width side positive (Nat.cast_pos.mpr valPos)
    (add_nonneg bottom nonnegative)
  have translate (entry : ℝ) :
      max (floorPoint width + shift side value) entry =
        max (floorPoint width) (entry - shift side value) + shift side value := by
    rw [← max_add_add_right, sub_add_cancel]
  rw [translate, translate, add_sub_add_right_eq_sub] at bound
  exact bound.trans (add_le_add le_rfl small)

theorem span_le (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) :
    span data width side value ≤ (width : ℝ) * data.denominator / value := by
  have diff : data.plateRight width side value - data.plateLeft width side value =
      (width : ℝ) * data.denominator / value := by
    cases side <;> simp only [EndData.plateLeft, EndData.plateRight, Bool.false_eq_true, ↓reduceIte]
      <;> ring
  have pos : 0 ≤ (width : ℝ) * data.denominator / value := by positivity
  rw [span, sub_le_iff_le_add, upperEdge]
  refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_left pos)) ?_
  have bottom : data.plateLeft width side value - shift side value ≤
      lowerEdge data width side value := le_max_right _ _
  linarith only [bottom, diff]

end Jacobsthal.Page
