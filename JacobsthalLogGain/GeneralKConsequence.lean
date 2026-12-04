/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.DivisorRuns
public import JacobsthalLogGain.SignedIntervals
public import JacobsthalLogGain.Progression

@[expose] public section

namespace LogGain.GeneralK
open Filter Asymptotics

theorem fixed_gain_of_core (base : CoreEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ (fun k : ℕ => (jacobsthalMax k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ)^2/(Real.log k)^δ) := by
  simpa only [jacobsthalMax_eq_H] using
    general_log_gain base LogGain.ProgressionBridge.progression_estimate
      LogGain.ProgressionBridge.padded_progression_estimate

theorem all_runs_of_core (base : CoreEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ l : ℕ, NonCoprimeRun k l → ((l+1:ℕ):ℝ) ≤ (k:ℝ)^2/(Real.log k)^δ := by
  obtain ⟨κ,hk,hk1,c,hc,ret⟩ := retained_of_estimates base
    (tail_of_progression_and_prime_mass LogGain.ProgressionBridge.progression_estimate dyadic_prime_mass)
  refine ⟨2*κ,by positivity,?_⟩
  filter_upwards [uniform_run_bound hk hk1 hc ret LogGain.ProgressionBridge.padded_progression_estimate]
    with k hb l hrun
  exact hb.2 l ((covered_iff_noncoprime k l).mpr hrun)


/-- The sInf / signed-interval form of the Formal Conjectures function. -/
theorem signed_gain_of_core (base : CoreEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ (fun k : ℕ => (jacobsthalFunction k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ)^2/(Real.log k)^δ) := by
  obtain ⟨κ,hk,hk1,c,hc,ret⟩ := retained_of_estimates base
    (tail_of_progression_and_prime_mass LogGain.ProgressionBridge.progression_estimate dyadic_prime_mass)
  exact ⟨2*κ, by positivity,
    signed_fixed_gain hk hk1 hc ret LogGain.ProgressionBridge.padded_progression_estimate⟩

end LogGain.GeneralK
