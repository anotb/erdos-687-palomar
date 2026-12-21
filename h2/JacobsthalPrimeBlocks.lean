-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalExpansion

@[expose] public section

open Real Finset Filter
open scoped Topology Classical

noncomputable section

namespace Jacobsthal.EndData

variable {width : ℕ → ℕ} {residue : ℕ → ℕ → ℕ} {data : ℕ → EndData}
  {profiles : ℕ → Character.Profile} {errors : ℕ → ℝ}

def BlockApprox (data : EndData) (width : ℕ) (residue : ℕ → ℕ)
    (profile : Character.Profile) (error : ℝ) : Prop :=
  ∀ side, ∀ value ∈ profile.law.samples,
    |data.blockRate width residue side value - profile.prediction side value| ≤
      error * profile.law.allowance (log width ^ (0.2 : ℝ)) value

theorem pool_mass (grows : Tendsto width atTop atTop)
    (params : ∀ᶠ index in atTop, (data index).LayerParams (width index) (residue index)
      (profiles index).law)
    (low : ∀ᶠ index in atTop, (data index).low = ⌊exp (log (width index) ^ (0.1 : ℝ))⌋₊) :
    Tendsto (fun index => ∑ value ∈ (profiles index).law.samples,
      (profiles index).law.mass value) atTop (𝓝 1) := by
  have high : Tendsto (fun index => log (width index) ^ (0.1 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).comp (log_budget_limit.comp grows)
  refine Character.Law.sample_limit (laws := fun index => (profiles index).law) high ?_
  filter_upwards [params, low] with index bounds cutoff
  constructor
  · rw [bounds.cutoff, ← rpow_mul_natCast (log_nonneg bounds.large)]
    norm_num
  · intro prime member
    exact ((bounds.pool prime).mp member).2.1.trans_eq cutoff

theorem expansion_of_blocks (grows : Tendsto width atTop atTop)
    (params : ∀ᶠ index in atTop, (data index).LayerParams (width index) (residue index)
      (profiles index).law)
    (low : ∀ᶠ index in atTop, (data index).low = ⌊exp (log (width index) ^ (0.1 : ℝ))⌋₊)
    (small : Tendsto errors atTop (𝓝 0))
    (estimates : ∀ᶠ index in atTop, 0 ≤ errors index ∧
      (data index).BlockApprox (width index) (residue index) (profiles index) (errors index)) :
    Tendsto (fun index =>
      (((data index).initial (width index) (residue index)).card : ℝ) /
        ((width index : ℝ) / log (width index)) -
        (1 - (profiles index).attenuation * (profiles index).expectation)) atTop (𝓝 0) := by
  have mass := (pool_mass grows params low).sub_const 1
  have allowance := small.const_mul 6
  rw [sub_self] at mass
  rw [mul_zero] at allowance
  have lower := mass.sub allowance
  have upper := mass.add allowance
  rw [sub_zero] at lower
  rw [add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [params, estimates] with index bounds localBounds
    have result := abs_le.mp (bounds.expansion localBounds.1 localBounds.2)
    linarith only [result.1]
  · filter_upwards [params, estimates] with index bounds localBounds
    have result := abs_le.mp (bounds.expansion localBounds.1 localBounds.2)
    linarith only [result.2]

end Jacobsthal.EndData
