module

public import JacobsthalRoot

@[expose] public section

/-! Uniform estimates for arbitrary forbidden classes in an integer interval. -/

open Filter Finset
open scoped Classical
noncomputable section
namespace IntervalRate

/-- Points of [0,m) missing one prescribed residue per prime strictly below z. -/
def survivors (m : ℕ) (z : ℝ) (r : ℕ → ℕ) : Finset ℕ :=
  (range m).filter fun n => ∀ p : ℕ, p.Prime → (p : ℝ) < z → n % p ≠ r p % p

theorem survivors_sqrt (m : ℕ) (r : ℕ → ℕ) :
    survivors m (Real.sqrt m) r = Jacobsthal.rootSet m r := rfl

/-- A fixed positive coefficient at the square-root cutoff. -/
def RootBound : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ r : ℕ → ℕ,
    τ * (m : ℝ) * Real.log (Real.log m)^2 / Real.log m^2 ≤
      ((Jacobsthal.rootSet m r).card : ℝ)

/-- The same order after sieving up to a superlogarithmic multiple of √m. -/
def BeyondRootBound : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ r : ℕ → ℕ,
    δ * (m : ℝ) * Real.log (Real.log m)^2 / Real.log m^2 ≤
      ((survivors m (Real.sqrt m * Real.exp (δ * Real.log (Real.log m)^2)) r).card : ℝ)

end IntervalRate
