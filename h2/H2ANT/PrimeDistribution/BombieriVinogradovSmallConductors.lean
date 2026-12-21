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

noncomputable section

open Finset
open scoped Classical

namespace H2ANT.PrimeDistribution

/-- An exponential saving in the square root of a logarithm absorbs an
arbitrary fixed real power of the logarithm. -/
theorem log_rpow_mul_exp_neg_sqrt_log_le (A : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K > 0, ∀ {x : ℝ}, 1 ≤ Real.log x →
      Real.log x ^ A * Real.exp (-γ * Real.sqrt (Real.log x)) ≤ K := by
  let m := ⌈2 * A⌉₊
  refine ⟨(m.factorial : ℝ) / γ ^ m, by positivity, fun {x} hx => ?_⟩
  let y := Real.sqrt (Real.log x)
  have hy : 1 ≤ y := Real.one_le_sqrt.mpr hx
  have hs : y ^ 2 = Real.log x := Real.sq_sqrt (by linarith)
  have hpow : Real.log x ^ A ≤ y ^ m := by
    rw [← hs, ← Real.rpow_two, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy (Nat.le_ceil _)
  have hf := Real.pow_div_factorial_le_exp (γ * y) (mul_nonneg hγ.le (by linarith : 0 ≤ y)) m
  rw [mul_pow, div_le_iff₀ (by positivity)] at hf
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    div_mul_eq_mul_div, le_div_iff₀ (pow_pos hγ m)]
  exact (mul_le_mul_of_nonneg_right hpow (pow_nonneg hγ.le _)).trans (by linarith only [hf])

end H2ANT.PrimeDistribution
