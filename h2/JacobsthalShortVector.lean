-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalReduced

@[expose] public section

open Real

namespace Jacobsthal.Grid

theorem short_vector {line : ℝ × ℝ} {left right : Point} {span root : ℕ}
    (a : onGraph line left) (b : onGraph line right) (ordered : left.1 < right.1)
    (low : left.2 ≤ root) (high : left.1 ≤ root) (horizontal : right.1 - left.1 ≤ span)
    (vertical : ((right.2 : ℤ) - left.2).natAbs ≤ span) :
    ∃ center : ℚ, center.den ≤ span ∧ center.num.natAbs ≤ 2 * span * root ∧
      ∀ point : Point, onGraph line point → ∀ prime : ℕ, prime.Prime → span < prime →
        prime ∣ point.1 → center.num ≡ (center.den : ℤ) * point.2 [ZMOD prime] := by
  let denom := right.1 - left.1
  let rise := (right.2 : ℤ) - left.2
  let numerator := (denom : ℤ) * left.2 - rise * left.1
  have triangle (first second : ℤ) :
      (first - second).natAbs ≤ first.natAbs + second.natAbs := by
    have estimate : ((first - second).natAbs : ℤ) ≤ ((first.natAbs + second.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs, sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le first (-second)
    exact_mod_cast estimate
  have bound : numerator.natAbs ≤ 2 * span * root := by
    unfold numerator
    refine (triangle _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast, two_mul, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul horizontal low) (Nat.mul_le_mul vertical high)
  obtain ⟨center, small, bounded, reduce⟩ :=
    reduce_intercept (Nat.sub_pos_of_lt ordered) horizontal bound
  refine ⟨center, small, bounded, ?_⟩
  intro point hit prime isPrime large divides
  have identity : (denom : ℤ) * point.2 - numerator = rise * point.1 := by
    rw [← Int.cast_inj (α := ℝ)]
    unfold numerator rise denom
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_sub ordered.le]
    unfold onGraph at a b hit
    rw [a, b, hit]
    ring
  apply reduce prime point.2 isPrime large
  rw [Int.modEq_iff_dvd, identity]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr divides) _

end Jacobsthal.Grid
