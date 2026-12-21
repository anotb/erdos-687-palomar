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
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate

namespace Jacobsthal.Grid

theorem coeff_swap (poly : ℝ[X][Y]) (hor vert : ℕ) :
    ((Bivariate.swap poly).coeff hor).coeff vert = (poly.coeff vert).coeff hor := by
  induction poly using Polynomial.induction_on' with
  | add left right leftEq rightEq =>
    simp only [_root_.map_add, coeff_add, leftEq, rightEq]
  | monomial outer coeffs =>
    induction coeffs using Polynomial.induction_on' with
    | add left right leftEq rightEq =>
      simp only [_root_.map_add, coeff_add, leftEq, rightEq]
    | monomial inner scalar =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases horEq : inner = hor <;> by_cases vertEq : outer = vert <;>
        simp only [coeff_monomial, horEq, vertEq, ↓reduceIte, coeff_zero]

theorem inner_iff {poly : ℝ[X][Y]} {degree : ℕ} :
    (∀ power, (poly.coeff power).natDegree ≤ degree) ↔ (Bivariate.swap poly).natDegree ≤ degree := by
  constructor
  · intro bound
    refine natDegree_le_iff_coeff_eq_zero.mpr fun hor large => ?_
    ext vert : 2
    rw [coeff_swap, coeff_zero]
    exact natDegree_le_iff_coeff_eq_zero.mp (bound vert) hor large
  · intro bound vert
    refine natDegree_le_iff_coeff_eq_zero.mpr fun hor large => ?_
    rw [← coeff_swap, natDegree_le_iff_coeff_eq_zero.mp bound hor large, coeff_zero]

theorem inner_of_dvd {poly part : ℝ[X][Y]} {degree : ℕ} (valid : poly ≠ 0)
    (bound : ∀ power, (poly.coeff power).natDegree ≤ degree) (divides : part ∣ poly) :
    ∀ power, (part.coeff power).natDegree ≤ degree := by
  have nonzero : Bivariate.swap poly ≠ 0 := by
    intro vanish
    apply valid
    apply (Bivariate.swap (R := ℝ)).injective
    rw [vanish, _root_.map_zero]
  have swapped : Bivariate.swap part ∣ Bivariate.swap poly :=
    _root_.map_dvd (Bivariate.swap (R := ℝ)) divides
  exact inner_iff.mpr ((natDegree_le_of_dvd swapped nonzero).trans (inner_iff.mp bound))

end Jacobsthal.Grid
