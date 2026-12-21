-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLinePaths

@[expose] public section

open Real

namespace Jacobsthal.Grid

noncomputable def major (line : ℝ × ℝ) (point : Point) : ℕ :=
  if |line.1| ≤ 1 then point.1 else point.2

private theorem slot_close {left right span : ℕ} (pos : 0 < span)
    (same : left / span = right / span) : |(right : ℝ) - left| ≤ span := by
  have first := Nat.mod_add_div left span
  have second := Nat.mod_add_div right span
  rw [same] at first
  have low := Nat.mod_lt left pos
  have high := Nat.mod_lt right pos
  have forward : right ≤ span + left := by omega
  have backward : left ≤ span + right := by omega
  have lower : (left : ℝ) ≤ (span : ℝ) + right := by exact_mod_cast backward
  refine abs_le.mpr ⟨by linarith only [lower], sub_le_iff_le_add.mpr ?_⟩
  exact_mod_cast forward

theorem major_close {line : ℝ × ℝ} {left right : Point} {span : ℕ}
    (pos : 0 < span) (leftOn : onGraph line left) (rightOn : onGraph line right)
    (same : major line left / span = major line right / span) :
    right.1 - left.1 ≤ span ∧ ((right.2 : ℤ) - left.2).natAbs ≤ span := by
  have close := slot_close pos same
  have ratio : |(right.2 : ℝ) - left.2| = |line.1| * |(right.1 : ℝ) - left.1| := by
    unfold onGraph at leftOn rightOn
    rw [rightOn, leftOn, ← abs_mul]
    congr 1
    ring
  have both : |(right.1 : ℝ) - left.1| ≤ span ∧ |(right.2 : ℝ) - left.2| ≤ span := by
    by_cases flat : |line.1| ≤ 1
    · simp only [major, flat, ↓reduceIte] at close
      exact ⟨close, ratio.trans_le ((mul_le_of_le_one_left (abs_nonneg _) flat).trans close)⟩
    · simp only [major, flat, ↓reduceIte] at close
      exact ⟨(le_mul_of_one_le_left (abs_nonneg _) (le_of_not_ge flat)).trans
        (ratio.symm.trans_le close), close⟩
  constructor
  · have forward : right.1 ≤ span + left.1 := by
      exact_mod_cast sub_le_iff_le_add.mp (abs_le.mp both.1).2
    omega
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs, Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast]
    exact both.2

end Jacobsthal.Grid
