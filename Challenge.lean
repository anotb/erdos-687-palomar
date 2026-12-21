/-
Copyright 2026 The Formal Conjectures Authors (covering and Jacobsthal definitions).
Copyright 2026 Rahil Banthia (adaptation). Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Lattice.Nat

/-!
# Uniform survivor counts, prime coverings and Jacobsthal's function

Each prime removes one arbitrary residue class. The first two theorems
retain the statements of PALOMAR-2026-12-04-000091, version 1.
The following two give stronger upper bounds. The principal additions
count the points left over even when one can choose the primes themselves.

The covering and Jacobsthal definitions follow Erdős problems 687 and 970.
The minimum W follows Banks, Ford and Tao, Large prime gaps and probabilistic
models, equations (1.9), (1.11) and (1.12), and section 1.7, question 1.
These comparison statements are separate from the proof.
-/
@[expose] public section
open Filter Asymptotics
namespace PrimeCovering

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
      (fun x : ℕ ↦ (x : ℝ)^2 / (Real.log x)^(2 + (1/8 : ℝ))) := by sorry

/-- The maximal Jacobsthal function admits the same fixed logarithmic saving. -/
theorem jacobsthal_bound :
    (fun k : ℕ ↦ (h k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)^2 / (Real.log k)^(1/8 : ℝ)) := by sorry

/-- Uniform bound on the greatest interval length covered by all primes up to x. -/
theorem covering_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      (Y x : ℝ) ≤ (x : ℝ)^2 * Real.exp (-c * Real.log (Real.log x)^2) := by sorry

/-- The corresponding estimate with a budget of k distinct prime factors. -/
theorem jacobsthal_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      (h k : ℝ) ≤ (k : ℝ)^2 * Real.exp (-c * Real.log (Real.log k)^2) := by sorry

end PrimeCovering

open Finset
open scoped Classical
noncomputable section
namespace BanksFordTao

/-- The closed interval from 0 to y with the inclusive prime threshold. -/
def sifted (y : ℝ) (a : ℕ → ℕ) : Finset ℕ :=
  (Icc 0 ⌊y⌋₊).filter fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.sqrt (y / Real.log y) → ¬ n ≡ a p [MOD p]

/-- Minimum number left by any simultaneous choice of the classes. -/
def W (y : ℝ) : ℕ :=
  sInf (Set.range fun a : ℕ → ℕ => (sifted y a).card)

/-- The infimum is attained. -/
theorem W_attained (y : ℝ) : ∃ a : ℕ → ℕ, (sifted y a).card = W y := by sorry

/-- Every assignment leaves at least the minimum. -/
theorem W_le (y : ℝ) (a : ℕ → ℕ) : W y ≤ (sifted y a).card := by sorry

/-- Quantitative improvement of the lower estimate in (1.12). -/
theorem W_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop,
      c * y * (Real.log (Real.log y))^2 / (Real.log y)^2 ≤ (W y : ℝ) := by sorry

/-- The ratio to the lower scale in (1.12) tends to infinity. -/
theorem tendsto_W :
    Tendsto (fun y : ℝ => (W y : ℝ) * Real.log y ^ 2 / (y * Real.log (Real.log y)))
      atTop atTop := by sorry

/-- An interval of length m, starting at zero, with a larger, strict prime cutoff. -/
theorem survivor_count :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ → ℕ,
      δ * (m : ℝ) * (Real.log (Real.log m))^2 / (Real.log m)^2 ≤
        (((range m).filter fun n =>
          ∀ p : ℕ, p.Prime →
            (p : ℝ) < Real.sqrt m * Real.exp (δ * (Real.log (Real.log m))^2) →
            n % p ≠ a p % p).card : ℝ) := by sorry

end BanksFordTao

namespace IntervalRate

/-- Any set of at most k primes, with no upper bound on their sizes.
The same positive constant controls both the length and the count. -/
theorem arbitrary_primes :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      (k : ℝ)^2 * Real.exp (-c * Real.log (Real.log k)^2) ≤ (m : ℝ) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k → ∀ r : ℕ → ℕ,
      c * (m : ℝ) * Real.log (Real.log m)^2 / Real.log m^2 ≤
        (((range m).filter fun n => ∀ p ∈ P, n % p ≠ r p % p).card : ℝ) := by sorry

end IntervalRate
end
