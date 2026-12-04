/-
Copyright 2026 The Formal Conjectures Authors (covering and Jacobsthal definitions).
Copyright 2026 Rahil Banthia (adaptation). Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.PrimeFin
import JacobsthalLogGain.ExplicitUnrestricted
import JacobsthalLogGain.GeneralKExact

/-!
# Fixed logarithmic upper bounds for prime coverings and Jacobsthal's function

The two functions below use the interval conventions of Erdős problems 687 and 970.
-/
@[expose] public section
namespace PrimeCovering
open Filter Asymptotics

/-- The chosen classes modulo the primes up to `x` cover every position from 1 to `y`. -/
def Covered (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

/-- The greatest length of a covered interval for a given prime cutoff. -/
noncomputable def Y (x : ℕ) : ℕ := sSup {y : ℕ | Covered x y}

/-- Every signed interval of length `m` meets the integers coprime to each positive
modulus with at most `k` distinct prime factors. -/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/-- The least interval length with this uniform coprimality property. -/
noncomputable def h (k : ℕ) : ℕ := sInf {m : ℕ | IsJacobsthalBound k m}

/-- The maximal covering length has a fixed logarithmic saving beyond the square of the logarithm. -/
theorem covering_bound :
    (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ)^2 / (Real.log x)^(2 + (1/8 : ℝ))) := LogGain.Verified.one_eighth

/-- The maximal Jacobsthal function admits the same fixed logarithmic saving. -/
theorem jacobsthal_bound :
    (fun k : ℕ ↦ (h k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)^2 / (Real.log k)^(1/8 : ℝ)) := LogGain.GeneralK.signed_jacobsthal_log_1_8

end PrimeCovering
