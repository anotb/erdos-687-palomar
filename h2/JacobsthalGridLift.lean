-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCurve
public import JacobsthalGridFactors

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate

namespace Jacobsthal.Cartesian

open Interpolation

theorem Curve.realize {limit : ℕ} (curve : Curve limit) :
    ∃ poly : ℝ[X][Y], poly ≠ 0 ∧ poly.natDegree ≤ limit ∧
      (∀ power, (poly.coeff power).natDegree ≤ limit) ∧
      ∀ left height : ℕ, curve.through left height → poly.evalEval (left : ℝ) (height : ℝ) = 0 := by
  let embed := Int.castRingHom ℝ
  have faithful : Function.Injective embed := Int.cast_injective
  have inner : Function.Injective (mapRingHom embed) := Polynomial.map_injective embed faithful
  refine ⟨(bivariate curve.table).map (mapRingHom embed),
    (Polynomial.map_ne_zero_iff inner).mpr curve.nonzero, ?_, ?_, ?_⟩
  · refine natDegree_map_le.trans ?_
    unfold bivariate
    apply natDegree_sum_le_of_forall_le
    intro index _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact (Nat.le_of_lt_succ index.2.isLt).trans curve.short
  · intro power
    rw [coeff_map]
    change (((bivariate curve.table).coeff power).map embed).natDegree ≤ limit
    refine natDegree_map_le.trans ?_
    rw [bivariate, finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro index _
    rw [coeff_C_mul_X_pow]
    split
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      exact (Nat.le_of_lt_succ index.1.isLt).trans curve.short
    · simp
  · intro left height hit
    have castPoint (value : ℕ) : embed (value : ℤ) = (value : ℝ) := by
      change ((value : ℤ) : ℝ) = (value : ℝ)
      exact Int.cast_natCast value
    have mapped := map_mapRingHom_evalEval embed (bivariate curve.table) (left : ℤ) (height : ℤ)
    unfold Curve.through at hit
    rw [castPoint left, castPoint height, hit, embed.map_zero] at mapped
    exact mapped

end Jacobsthal.Cartesian
