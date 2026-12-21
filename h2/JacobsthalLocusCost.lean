-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Narrowed Mathlib imports for the Windows build.
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Jacobsthal.Interpolation

private theorem lower_power {count budget rate : ℝ} {degree : ℕ}
    (pos : 0 < rate) (nonneg : 0 ≤ count) (power : rate ^ 8 ≤ rate ^ degree)
    (few : count ≤ budget / rate ^ degree) : count * rate ^ 8 ≤ budget :=
  (mul_le_mul_of_nonneg_left power nonneg).trans
    ((le_div_iff₀ (pow_pos pos degree)).mp few)

theorem locus_cost {rate band top degree charge size count : ℝ}
    (large : 100 ≤ rate) (mass : 0 < band) (positive : 1 ≤ degree) (nonneg : 0 ≤ count)
    (small : 100 * top ≤ rate) (topPos : 1 ≤ top) (many : 100 * size ≤ rate * band)
    (floorLow : size ≤ degree * rate ^ 4) (floorHigh : degree * rate ^ 4 ≤ 2 * size)
    (few : count ≤ 2 * size * band / rate ^ 100)
    (cost : degree ^ 2 * charge ≤ count * (2 * degree) * top) :
    2 * degree + charge + 2 * degree * top < band / rate ^ 2 := by
  have ratePos : 0 < rate := by linarith only [large]
  have degreePos : 0 < degree := by linarith only [positive]
  have topPositive : 0 < top := by linarith only [topPos]
  have power : rate ^ 8 ≤ rate ^ 100 :=
    pow_le_pow_right₀ (by linarith only [large]) (by norm_num)
  have reduced := lower_power ratePos nonneg power few
  have countBound : count * rate ^ 4 ≤ 2 * degree * band := by
    apply (mul_le_mul_iff_left₀ (pow_pos ratePos 4)).mp
    linarith only [reduced, mul_le_mul_of_nonneg_right floorLow mass.le]
  have chargeBound : charge * rate ^ 4 ≤ 4 * band * top := by
    apply (mul_le_mul_iff_right₀ (pow_pos degreePos 2)).mp
    linarith only [mul_le_mul_of_nonneg_right cost (pow_pos ratePos 4).le,
      mul_le_mul_of_nonneg_right countBound (show 0 ≤ 2 * degree * top by positivity)]
  have weighted : charge * rate ^ 2 ≤ band / 25 := by
    apply (mul_le_mul_iff_left₀ (pow_pos ratePos 2)).mp
    have grows : rate ≤ rate ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_right ratePos.le (by linarith only [large])
    linarith only [chargeBound, mul_le_mul_of_nonneg_left small mass.le,
      mul_le_mul_of_nonneg_left grows mass.le]
  have units : degree * rate ^ 3 ≤ band / 50 := by
    apply (mul_le_mul_iff_left₀ ratePos).mp
    linarith only [many, floorHigh]
  have scale : 2 + 2 * top ≤ rate / 25 := by linarith only [topPos, small]
  have base : (2 * degree + 2 * degree * top) * rate ^ 2 ≤ band / 1250 := by
    linarith only [units, mul_le_mul_of_nonneg_right scale (show 0 ≤ degree * rate ^ 2 by positivity)]
  rw [lt_div_iff₀ (pow_pos ratePos 2)]
  linarith only [weighted, base, mass]

end Jacobsthal.Interpolation
