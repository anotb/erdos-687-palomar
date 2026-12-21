module

public import PrimeCovering.Consequences
public import IntervalRate.Minimum
public import IntervalRate.Main
public import IntervalRate.Arbitrary

@[expose] public section

/-!
# A quantitative lower bound for the interval sieve

The interval counts, their uniformity in the residue classes and the
extremum over the real cutoff are specified without any analytic hypothesis.
-/

open Filter Finset
open scoped Classical
noncomputable section

namespace BanksFordTao

theorem W_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop,
      c * y * (Real.log (Real.log y))^2 / (Real.log y)^2 ≤ (W y : ℝ) :=
  of_integer_bound IntervalRate.root_bound

theorem tendsto_W :
    Tendsto (fun y : ℝ => (W y : ℝ) * Real.log y ^ 2 / (y * Real.log (Real.log y)))
      atTop atTop :=
  tendsto_of_rate W_lower

theorem survivor_count :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ℕ → ℕ,
      δ * (m : ℝ) * (Real.log (Real.log m))^2 / (Real.log m)^2 ≤
        (((range m).filter fun n =>
          ∀ p : ℕ, p.Prime →
            (p : ℝ) < Real.sqrt m * Real.exp (δ * (Real.log (Real.log m))^2) →
            n % p ≠ a p % p).card : ℝ) :=
  IntervalRate.beyond_root_bound

end BanksFordTao

namespace IntervalRate

/-- A quantitative form of the covering bound. Only the cardinality of the
set of primes is restricted. The cutoff is uniform in all residue classes. -/
theorem arbitrary_primes :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      (k : ℝ)^2 * Real.exp (-c * Real.log (Real.log k)^2) ≤ (m : ℝ) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k → ∀ r : ℕ → ℕ,
      c * (m : ℝ) * Real.log (Real.log m)^2 / Real.log m^2 ≤
        (((range m).filter fun n => ∀ p ∈ P, n % p ≠ r p % p).card : ℝ) :=
  length_form (arbitrary_of_beyond beyond_root_bound)

end IntervalRate

namespace PrimeCovering
open Asymptotics

/-- The maximal covering length has a fixed logarithmic saving beyond the square of the logarithm. -/
theorem covering_bound :
    (fun x : ℕ ↦ (Y x : ℝ)) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ)^2 / (Real.log x)^(2 + (1/8 : ℝ))) :=
  covering_bound_of IntervalRate.arbitrary_primes

/-- The maximal Jacobsthal function admits the same fixed logarithmic saving. -/
theorem jacobsthal_bound :
    (fun k : ℕ ↦ (h k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ)^2 / (Real.log k)^(1/8 : ℝ)) :=
  jacobsthal_bound_of IntervalRate.arbitrary_primes

/-- Uniform bound on the greatest interval length covered by all primes up to x. -/
theorem covering_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      (Y x : ℝ) ≤ (x : ℝ)^2 * Real.exp (-c * Real.log (Real.log x)^2) :=
  covering_rate_of IntervalRate.arbitrary_primes

/-- The corresponding estimate with a budget of k distinct prime factors. -/
theorem jacobsthal_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      (h k : ℝ) ≤ (k : ℝ)^2 * Real.exp (-c * Real.log (Real.log k)^2) :=
  jacobsthal_rate_of IntervalRate.arbitrary_primes

end PrimeCovering
