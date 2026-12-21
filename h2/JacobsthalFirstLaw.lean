-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRootMean
public import JacobsthalPaths

@[expose] public section

open Real Finset Filter
open scoped Topology Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

abbrev Choices (width : ℕ) := ↥(openBand (log width))

variable {width : ℕ}

def firstLaw (positive : 0 < bandMass (log width)) : Paths.Law (Choices width) where
  weight prime := (1 / (prime.val : ℝ)) / bandMass (log width)
  nonneg prime := by positivity
  total := by
    rw [← sum_div]
    have mass : (∑ prime : Choices width, 1 / (prime.val : ℝ)) = bandMass (log width) := by
      exact sum_attach (openBand (log width)) (fun prime => 1 / (prime : ℝ))
    rw [mass, div_self positive.ne']

theorem first_expectation (positive : 0 < bandMass (log width)) (profile : Profile)
    (constant : ℝ) (residue : ℕ → ℕ) :
    (∑ prime : Choices width, (firstLaw positive).weight prime *
      firstPay profile constant width residue prime.val) = firstMean profile constant width residue := by
  simp only [firstLaw, div_mul_eq_mul_div _ (bandMass _) _, ← sum_div, firstMean]
  exact congrArg (fun amount => amount / bandMass (log width))
    (sum_attach (openBand (log width))
      (fun prime => (1 / (prime : ℝ)) * firstPay profile constant width residue prime))

theorem first_atoms : ∀ᶠ width : ℕ in atTop, ∃ positive : 0 < bandMass (log width),
    ∀ prime : Choices width, 1 / (prime.val : ℝ) ≤ (firstLaw positive).weight prime ∧
      (firstLaw positive).weight prime ≤ 2 / (prime.val : ℝ) := by
  have limit := bandMass_limit.comp log_budget_limit
  have low : (1 : ℝ) / 2 < log 2 := by linarith [Real.log_two_gt_d9]
  have high : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  filter_upwards [limit.eventually (le_mem_nhds low), limit.eventually (ge_mem_nhds high)] with width lower upper
  change 1 / 2 ≤ bandMass (log width) at lower
  change bandMass (log width) ≤ 1 at upper
  have positive : 0 < bandMass (log width) := by linarith
  refine ⟨positive, fun prime => ⟨?_, ?_⟩⟩
  · exact le_div_iff₀ positive |>.mpr (mul_le_of_le_one_right (by positivity) upper)
  · exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 / (prime.val : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2) lower).trans_eq (by ring)

variable {profile : Profile} {threshold constant : ℝ}

theorem Inputs.first_tail (facts : Inputs profile threshold constant)
    (positive : 0 < bandMass (log width)) (long : 8 * threshold ≤ log width)
    (residue : ℕ → ℕ) (cutoff : ℝ) :
    cutoff * (firstLaw positive).prob (fun prime =>
      cutoff ≤ firstPay profile constant width residue prime.val) ≤
      firstMean profile constant width residue := by
  rw [← first_expectation positive, Paths.Law.prob, mul_sum]
  apply sum_le_sum
  intro prime _
  split_ifs with hit
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hit ((firstLaw positive).nonneg prime)
  · rw [mul_zero]
    exact mul_nonneg ((firstLaw positive).nonneg prime) (zero_le_one.trans
      (facts.first_energy_one long residue (mem_filter.mp prime.property).1))

theorem Inputs.obstruction_tail (facts : Inputs profile threshold constant) (seq : Obstruction)
    {delta epsilon : ℝ} (level : 0 < delta) (error : 0 < epsilon) :
    ∀ᶠ index in atTop, ∃ positive : 0 < bandMass (log (seq.width index)),
      (firstLaw positive).prob (fun prime => delta * log (log (seq.width index)) ^ 2 ≤
        firstPay profile constant (seq.width index) (seq.residue index) prime.val) < epsilon := by
  have small := (facts.obstruction_mean seq).eventually (gt_mem_nhds (mul_pos level error))
  filter_upwards [seq.width_limit.eventually first_atoms,
    (log_budget_limit.comp seq.width_limit).eventually_ge_atTop (8 * threshold),
    (loglog_budget_limit.comp seq.width_limit).eventually_gt_atTop 0, small]
    with index atoms long high bound
  obtain ⟨positive, _⟩ := atoms
  have scale : 0 < log (log (seq.width index)) ^ 2 := pow_pos high 2
  refine ⟨positive, lt_of_mul_lt_mul_left ?_ (mul_pos level scale).le⟩
  refine (facts.first_tail positive long (seq.residue index) _).trans_lt ?_
  exact ((div_lt_iff₀ scale).mp bound).trans_eq (by ring)

end Jacobsthal.Signed.Boundary
