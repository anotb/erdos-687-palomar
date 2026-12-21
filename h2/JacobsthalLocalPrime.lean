-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPositiveBlocks
public import JacobsthalAdaptiveFibers
public import JacobsthalConcrete

@[expose] public section

open Real Filter Finset
open scoped Topology Classical

namespace Jacobsthal

structure LocalPrimeEstimates (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData)
    (profiles : ℕ → Character.Profile) : Prop where
  parameters : ∀ᶠ index in atTop, (profiles index).denominator = (data index).denominator ∧
    (profiles index).logSize = log (width index) ∧
    (profiles index).law.cutoff = ⌊exp ((log (width index)) ^ (0.2 : ℝ))⌋₊ ∧
    ∀ prime : ℕ, prime ∈ (profiles index).law.pool ↔ prime.Prime ∧ prime ≤ (data index).low ∧
      ¬ prime ∣ (data index).denominator ∧ ¬ (data index).numerator ≡
        ((data index).denominator : ℤ) * residue index prime [ZMOD prime]
  effective : ∃ constant : ℝ, 0 < constant ∧ ∀ᶠ index in atTop,
    0 < (profiles index).conductor → constant / ((profiles index).conductor : ℝ) ^ 2 ≤ (profiles index).rate
  blocks : ∃ errors : ℕ → ℝ, Tendsto errors atTop (𝓝 0) ∧ ∀ᶠ index in atTop,
    0 ≤ errors index ∧
      (data index).BlockApprox (width index) (residue index) (profiles index) (errors index)
  positive : Exceptional profiles → ∃ errors : ℕ → ℝ, Tendsto errors atTop (𝓝 0) ∧ ∀ᶠ index in atTop,
    0 ≤ errors index ∧
      (data index).PositiveApprox (width index) (residue index) (profiles index) (errors index)
  fibers : Exceptional profiles → ∃ (constant : ℝ) (weight : ℕ → ℕ → ℝ),
    0 ≤ constant ∧ ∀ᶠ index in atTop,
      ((data index).finish (width index) (residue index) (profiles index) (weight index)).SplitFibers
        (width index) (residue index) constant

theorem LocalPrimeEstimates.combine {width : ℕ → ℕ} {residue : ℕ → ℕ → ℕ} {data : ℕ → EndData}
    {profiles : ℕ → Character.Profile} (localEstimates : LocalPrimeEstimates width residue data profiles)
    (grows : Tendsto width atTop atTop)
    (shape : ∀ᶠ index in atTop, (data index).Parameters (width index)) :
    PrimeEstimates width residue data profiles := by
  have high := (log_budget_limit.comp grows).eventually_ge_atTop 400
  have params : ∀ᶠ index in atTop, (data index).LayerParams (width index) (residue index)
      (profiles index).law := by
    filter_upwards [shape, localEstimates.parameters, high, grows.eventually_ge_atTop 1]
      with index bounds facts large one
    exact ⟨bounds.toGeometry, bounds.reduced, by exact_mod_cast one, facts.2.2.1, facts.2.2.2,
      le_trans (by norm_num) large⟩
  obtain ⟨_, small, estimate⟩ := localEstimates.blocks
  refine ⟨localEstimates.parameters, localEstimates.effective,
    EndData.expansion_of_blocks grows params (shape.mono fun _ facts => facts.low_eq) small estimate,
    ?_, ?_⟩
  · intro exceptional
    obtain ⟨_, tends, bound⟩ := localEstimates.positive exceptional
    exact EndData.positive_of_blocks params tends bound
  · intro exceptional
    obtain ⟨constant, weight, nonnegative, fibers⟩ := localEstimates.fibers exceptional
    obtain ⟨factor, positive, effective⟩ := localEstimates.effective
    refine ⟨constant + 1, weight, by positivity, ?_⟩
    filter_upwards [shape, high, fibers, effective, exceptional.2.2] with index bounds large split rate real
    have ratePos : 0 ≤ (profiles index).rate :=
      (div_nonneg positive.le (sq_nonneg _)).trans (rate real.1)
    exact split.estimates (filter_subset _ _) (mul_nonneg ratePos (Nat.cast_nonneg _))
      (bounds.switch_bounds large)

def LocalPrimeInput : Prop :=
  ∀ (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (data : ℕ → EndData), Tendsto width atTop atTop →
    (∀ᶠ index in atTop, (data index).Parameters (width index)) →
    ∃ profiles, LocalPrimeEstimates width residue data profiles

theorem target_of_local_primes (facts : LocalPrimeInput) : Target := by
  apply target_of_analytic
  intro width residue data grows shape
  obtain ⟨profiles, estimates⟩ := facts width residue data grows shape
  exact ⟨profiles, estimates.combine grows shape⟩

end Jacobsthal
