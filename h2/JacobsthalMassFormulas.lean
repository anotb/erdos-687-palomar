-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalScaled

@[expose] public section

open Real Filter
open scoped Topology

namespace Jacobsthal.Page.Family

variable (family : Family) {width : ℕ → ℕ} {residue : ℕ → ℕ → ℕ} {data : ℕ → EndData}

theorem blocks (residue : ℕ → ℕ → ℕ) (grows : Tendsto width atTop atTop)
    (shape : ∀ᶠ index in atTop, (data index).Parameters (width index)) :
    ∃ errors : ℕ → ℝ, Tendsto errors atTop (𝓝 0) ∧ ∀ᶠ index in atTop,
      0 ≤ errors index ∧ (data index).BlockApprox (width index) (residue index)
        (family.profiles width residue data index) (errors index) := by
  have small := (drift_limit.comp grows).const_mul 2
  rw [mul_zero] at small
  refine ⟨_, cost_limit grows small, ?_⟩
  filter_upwards [shape, grows.eventually family.typical,
    (log_budget_limit.comp grows).eventually_gt_atTop 0,
    (drift_limit.comp grows).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with index params typical high narrow
  refine ⟨cost_nonneg _ (mul_nonneg (by norm_num) (drift_nonneg _)), ?_⟩
  intro side value member
  exact (typical (data index) (residue index) side value params member).ordinary high narrow

theorem positive_blocks (grows : Tendsto width atTop atTop)
    (shape : ∀ᶠ index in atTop, (data index).Parameters (width index))
    (rare : Exceptional (family.profiles width residue data)) :
    ∃ errors : ℕ → ℝ, Tendsto errors atTop (𝓝 0) ∧ ∀ᶠ index in atTop,
      0 ≤ errors index ∧ (data index).PositiveApprox (width index) (residue index)
        (family.profiles width residue data index) (errors index) := by
  have small := (drift_limit.comp grows).add (rare.1.const_mul 4)
  rw [mul_zero, add_zero] at small
  refine ⟨_, cost_limit grows small, ?_⟩
  filter_upwards [shape, grows.eventually family.typical, grows.eventually family.buffer_bound,
    rare.2.2, (log_budget_limit.comp grows).eventually_gt_atTop 0,
    (drift_limit.comp grows).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with index params typical available occurs high narrow
  have enough := available (data index) (residue index) params occurs.1 occurs.2.1
  refine ⟨cost_nonneg _ (add_nonneg (drift_nonneg _)
    (mul_nonneg (by norm_num) (family.profiles width residue data index).exponent_nonneg)), ?_⟩
  intro side value member selected
  exact (typical (data index) (residue index) side value params member).positive high narrow
    selected enough

theorem layers (residue : ℕ → ℕ → ℕ) (grows : Tendsto width atTop atTop)
    (shape : ∀ᶠ index in atTop, (data index).Parameters (width index)) :
    ∀ᶠ index in atTop, (data index).LayerParams (width index) (residue index)
      (family.profiles width residue data index).law := by
  filter_upwards [shape, (log_budget_limit.comp grows).eventually_ge_atTop 16]
    with index params high
  exact family.params (residue index) params high

theorem expansion (residue : ℕ → ℕ → ℕ) (grows : Tendsto width atTop atTop)
    (shape : ∀ᶠ index in atTop, (data index).Parameters (width index)) :
    let profiles := family.profiles width residue data
    Tendsto (fun index =>
      (((data index).initial (width index) (residue index)).card : ℝ) /
        ((width index : ℝ) / log (width index)) -
        (1 - (profiles index).attenuation * (profiles index).expectation)) atTop (𝓝 0) := by
  obtain ⟨errors, small, estimates⟩ := family.blocks residue grows shape
  exact EndData.expansion_of_blocks grows (family.layers residue grows shape)
    (shape.mono fun _ params => params.low_eq) small estimates

theorem positive_limit (grows : Tendsto width atTop atTop)
    (shape : ∀ᶠ index in atTop, (data index).Parameters (width index))
    (rare : Exceptional (family.profiles width residue data)) :
    let profiles := family.profiles width residue data
    Tendsto (fun index =>
      (((data index).positive (width index) (residue index) (profiles index)).card : ℝ) /
        ((profiles index).rate * (width index : ℝ))) atTop (𝓝 1) := by
  obtain ⟨errors, small, estimates⟩ := family.positive_blocks grows shape rare
  have result := EndData.positive_of_blocks (family.layers residue grows shape) small estimates
  simpa only [sub_add_cancel, zero_add] using result.add rare.2.1

end Jacobsthal.Page.Family
