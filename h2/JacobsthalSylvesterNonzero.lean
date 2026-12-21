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
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate

namespace Jacobsthal.Grid

theorem resultant_nonzero {first second : ℝ[X][Y]} (irreducible : Irreducible first)
    (positive : 0 < first.natDegree) (separate : ¬ first ∣ second) :
    Polynomial.resultant first second ≠ 0 := by
  let embedding := algebraMap ℝ[X] (FractionRing ℝ[X])
  have injective : Function.Injective embedding :=
    IsFractionRing.injective ℝ[X] (FractionRing ℝ[X])
  have prim := irreducible.isPrimitive positive.ne'
  have mapped : Irreducible (first.map embedding) :=
    (prim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing ℝ[X])).mp irreducible
  have apart : ¬ first.map embedding ∣ second.map embedding := by
    intro divides
    exact separate ((prim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing ℝ[X])).mpr divides)
  have coprime : IsCoprime (first.map embedding) (second.map embedding) :=
    mapped.coprime_iff_not_dvd.mpr apart
  intro zero
  apply Polynomial.resultant_ne_zero _ _ coprime
  rw [natDegree_map_eq_of_injective injective first, natDegree_map_eq_of_injective injective second,
    resultant_map_map, zero, embedding.map_zero]

end Jacobsthal.Grid
