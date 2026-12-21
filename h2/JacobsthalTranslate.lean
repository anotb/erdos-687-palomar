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

open Finset Polynomial
open scoped Polynomial.Bivariate

noncomputable section

namespace Jacobsthal.Grid

def translate (poly : ℝ[X][Y]) (shift : ℤ × ℤ) : ℝ[X][Y] :=
  taylor (C (shift.2 : ℝ)) (poly.map (taylorAlgHom (shift.1 : ℝ)).toRingHom)

theorem translate_eval (poly : ℝ[X][Y]) (shift : ℤ × ℤ) (left height : ℝ) :
    (translate poly shift).evalEval left height =
      poly.evalEval (left + shift.1) (height + shift.2) := by
  rw [translate, evalEval, taylor_eval, ← map_add, eval_map]
  have same : (evalRingHom left).comp (taylorAlgHom (shift.1 : ℝ)).toRingHom =
      evalRingHom (left + shift.1) := by
    apply RingHom.ext
    intro item
    exact taylor_eval _ _ _
  rw [← coe_evalRingHom, hom_eval₂, same, coe_evalRingHom, eval_C, eval₂_evalRingHom]

theorem translate_outer (poly : ℝ[X][Y]) (shift : ℤ × ℤ) :
    (translate poly shift).natDegree ≤ poly.natDegree := by
  rw [translate, natDegree_taylor]
  exact natDegree_map_le

theorem translate_inner {degree : ℕ} {poly : ℝ[X][Y]}
    (bound : ∀ power, (poly.coeff power).natDegree ≤ degree)
    (shift : ℤ × ℤ) (power : ℕ) :
    ((translate poly shift).coeff power).natDegree ≤ degree := by
  rw [translate, taylor_coeff, eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro index _
  rw [hasseDeriv_coeff, coeff_map, ← map_pow, ← nsmul_eq_mul]
  refine (natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_smul_le _ _).trans ?_) (natDegree_C _).le)).trans_eq (Nat.add_zero _)
  change (taylor _ _).natDegree ≤ degree
  rw [natDegree_taylor]
  exact bound _

end Jacobsthal.Grid
