-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBridgePair

@[expose] public section

open Real Finset Filter

namespace Jacobsthal.Signed.Boundary

noncomputable def bridgeLawRate : ℝ := slabRate 0.157 0.160

theorem bridge_law_explicit : 0 < bridgeLawRate ∧ ∀ᶠ width : ℕ in atTop,
    ∃ law : Paths.Law (Bridges width), ∀ prime : Bridges width,
      bridgeLawRate * law.weight prime ≤ 1 / (prime.val : ℝ) := by
  obtain ⟨positive, lower⟩ := slab_rate (by norm_num : (0 : ℝ) < 0.157)
    (by norm_num : (0.157 : ℝ) < 0.160)
  refine ⟨positive, ?_⟩
  filter_upwards [log_budget_limit.eventually lower] with width enough
  let normalizer := ∑ prime : Bridges width, 1 / (prime.val : ℝ)
  have bound : bridgeLawRate ≤ normalizer := by
    have identity : normalizer = ∑ prime ∈ bridgeBand width, 1 / (prime : ℝ) :=
      sum_attach (bridgeBand width) (fun prime => 1 / (prime : ℝ))
    exact enough.trans_eq identity.symm
  have normalPos := positive.trans_le bound
  let law : Paths.Law (Bridges width) :=
    { weight := fun prime => (1 / (prime.val : ℝ)) / normalizer
      nonneg := fun prime => by positivity
      total := by
        rw [← sum_div]
        exact div_self normalPos.ne' }
  refine ⟨law, fun prime => ?_⟩
  exact (mul_le_mul_of_nonneg_right bound (law.nonneg prime)).trans_eq
    (mul_div_cancel₀ (1 / (prime.val : ℝ)) normalPos.ne')

theorem bridge_law : ∃ mass : ℝ, 0 < mass ∧ ∀ᶠ width : ℕ in atTop,
    ∃ law : Paths.Law (Bridges width), ∀ prime : Bridges width,
      mass * law.weight prime ≤ 1 / (prime.val : ℝ) :=
  ⟨bridgeLawRate, bridge_law_explicit⟩

theorem bridge_large : ∀ᶠ width : ℕ in atTop,
    (∀ prime : Choices width, Grid.cutoff width < prime.val) ∧
    (∀ prime : Bridges width, Grid.cutoff width < prime.val) := by
  filter_upwards [log_budget_limit.eventually_gt_atTop 0,
    loglog_budget_limit.eventually_ge_atTop 20] with width positive large
  have factor : 10 ≤ exp (0.9 * log (log width)) := by
    linarith only [large, add_one_le_exp (0.9 * log (log width))]
  have scale : 10 * log width ^ (0.1 : ℝ) ≤ log width := by
    refine (mul_le_mul_of_nonneg_right factor (rpow_pos_of_pos positive _).le).trans_eq ?_
    rw [rpow_def_of_pos positive, ← exp_add,
      show 0.9 * log (log width) + log (log width) * 0.1 = log (log width) by ring,
      exp_log positive]
  have above {prime : ℕ} (isPrime : prime.Prime) (low : 0.15 * log width ≤ log prime) :
      Grid.cutoff width < prime := by
    unfold Grid.cutoff
    rw [← not_le, Denominator.expFloor_iff isPrime.pos]
    linarith only [low, positive, scale]
  constructor
  · intro prime
    obtain ⟨isPrime, low, _⟩ := mem_band.mp (mem_filter.mp prime.property).1
    exact above isPrime (by linarith only [low, positive])
  · intro prime
    obtain ⟨isPrime, low, _⟩ := mem_band.mp prime.property
    exact above isPrime (by linarith only [low, positive])

end Jacobsthal.Signed.Boundary
