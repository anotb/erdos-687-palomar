-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPageProfile
public import JacobsthalLocalPrime

@[expose] public section

open Real Filter
open scoped Topology

noncomputable section

namespace Jacobsthal
namespace Page.Family

def profiles (family : Family) (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData)
    (index : ℕ) : Character.Profile :=
  family.profile (data index) (width index) (residue index)

variable (family : Family) (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData)

structure Estimates : Prop where
  blocks : ∃ errors : ℕ → ℝ, Tendsto errors atTop (𝓝 0) ∧ ∀ᶠ index in atTop,
    0 ≤ errors index ∧ (data index).BlockApprox (width index) (residue index)
      (family.profiles width residue data index) (errors index)
  positive : Exceptional (family.profiles width residue data) →
    ∃ errors : ℕ → ℝ, Tendsto errors atTop (𝓝 0) ∧ ∀ᶠ index in atTop,
      0 ≤ errors index ∧ (data index).PositiveApprox (width index) (residue index)
        (family.profiles width residue data index) (errors index)
  fibers : Exceptional (family.profiles width residue data) →
    ∃ (constant : ℝ) (weight : ℕ → ℕ → ℝ), 0 ≤ constant ∧ ∀ᶠ index in atTop,
      ((data index).finish (width index) (residue index) (family.profiles width residue data index)
        (weight index)).SplitFibers (width index) (residue index) constant

theorem localEstimates (facts : family.Estimates width residue data) :
    LocalPrimeEstimates width residue data (family.profiles width residue data) := by
  obtain ⟨gap, positive, rate⟩ := family.gap
  exact ⟨Eventually.of_forall fun index => ⟨rfl, rfl, rfl, pool_iff _ _ _⟩,
    ⟨gap, positive, Eventually.of_forall fun index =>
      rate (data index) (width index) (residue index)⟩, facts.blocks, facts.positive, facts.fibers⟩

def Input (family : Family) : Prop :=
  ∀ (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData), Tendsto width atTop atTop →
    (∀ᶠ index in atTop, (data index).Parameters (width index)) →
      family.Estimates width residue data

theorem target {family : Family} (estimates : family.Input) : Target := by
  apply target_of_local_primes
  intro width residue data grows shape
  exact ⟨_, family.localEstimates width residue data (estimates width residue data grows shape)⟩

end Page.Family

theorem target_of_page (estimates : ∀ family : Page.Family, family.Input) : Target := by
  obtain ⟨family⟩ := Page.exists_family
  exact Page.Family.target (estimates family)

end Jacobsthal
