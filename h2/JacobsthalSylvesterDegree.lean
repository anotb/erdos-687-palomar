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

private theorem det_degree {size degree : ℕ} (matrix : Matrix (Fin size) (Fin size) ℝ[X])
    (entries : ∀ row column, (matrix row column).natDegree ≤ degree) :
    matrix.det.natDegree ≤ size * degree := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro perm _
  have bound : (∏ column, matrix (perm column) column).natDegree ≤ size * degree := by
    calc
      _ ≤ ∑ column, (matrix (perm column) column).natDegree :=
        natDegree_prod_le Finset.univ (fun column => matrix (perm column) column)
      _ ≤ ∑ _column : Fin size, degree := Finset.sum_le_sum fun column _ => entries _ column
      _ = size * degree := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with sign | sign
  · rw [sign, one_smul]
    exact bound
  · rw [sign, Units.neg_smul, one_smul, natDegree_neg]
    exact bound

theorem resultant_degree {degree : ℕ} {first second : ℝ[X][Y]}
    (outerLeft : first.natDegree ≤ degree) (outerRight : second.natDegree ≤ degree)
    (innerLeft : ∀ power, (first.coeff power).natDegree ≤ degree)
    (innerRight : ∀ power, (second.coeff power).natDegree ≤ degree) :
    (Polynomial.resultant first second).natDegree ≤ 2 * degree ^ 2 := by
  calc
    _ ≤ (first.natDegree + second.natDegree) * degree := by
      rw [Polynomial.resultant]
      apply det_degree
      intro row column
      induction column using Fin.addCases with
      | left column =>
        rw [sylvester, Matrix.of_apply, Fin.addCases_left]
        split
        · exact innerRight _
        · simp
      | right column =>
        rw [sylvester, Matrix.of_apply, Fin.addCases_right]
        split
        · exact innerLeft _
        · simp
    _ ≤ (degree + degree) * degree := Nat.mul_le_mul_right degree (Nat.add_le_add outerLeft outerRight)
    _ = 2 * degree ^ 2 := by ring

end Jacobsthal.Grid
