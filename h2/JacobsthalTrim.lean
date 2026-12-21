-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSieve

@[expose] public section

open Finset Real

noncomputable section

namespace Jacobsthal.Denominator

theorem trim_sum {Index : Type} (weight : Index → ℝ) (unit : ∀ index, weight index ≤ 1)
    (pool : Finset Index) {target : ℝ} (pos : 0 ≤ target)
    (enough : target ≤ ∑ index ∈ pool, weight index) :
    ∃ chosen ⊆ pool, target ≤ ∑ index ∈ chosen, weight index ∧
      (∑ index ∈ chosen, weight index) ≤ target + 1 := by
  classical
  induction pool using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, enough, by simp; linarith⟩
  | @insert index rest fresh prior =>
    by_cases large : target ≤ ∑ item ∈ rest, weight item
    · obtain ⟨chosen, subset, bounds⟩ := prior large
      exact ⟨chosen, subset.trans (subset_insert _ _), bounds⟩
    · refine ⟨insert index rest, Subset.rfl, enough, ?_⟩
      rw [sum_insert fresh]
      linarith [unit index]

def mass (pool : Finset ℕ) := ∑ divisor ∈ pool, (divisor.totient : ℝ)⁻¹

theorem trim_mass {pool : Finset ℕ} {baseline gain : ℝ} (positive : 0 ≤ baseline)
    (large : 2 ≤ gain) (enough : baseline + 0.4 * gain ≤ mass pool) :
    ∃ chosen ⊆ pool, baseline + 0.4 * gain ≤ mass chosen ∧ mass chosen ≤ baseline + gain := by
  have unit (divisor : ℕ) : (divisor.totient : ℝ)⁻¹ ≤ 1 := by
    by_cases zero : divisor.totient = 0
    · simp [zero]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero)
  obtain ⟨chosen, subset, lower, upper⟩ := trim_sum _ unit pool (by linarith) enough
  exact ⟨chosen, subset, lower, upper.trans (by linarith)⟩

theorem discard_bound {values : Finset ℕ} {hits : ℕ → ℝ} {center threshold variance : ℝ}
    (separate : threshold < center)
    (bound : (∑ value ∈ values, (value : ℝ)⁻¹ * (hits value - center) ^ 2) ≤ variance) :
    (∑ value ∈ values with hits value < threshold, (value : ℝ)⁻¹) ≤ variance / (center - threshold) ^ 2 := by
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr separate) 2), sum_mul]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun value => hits value < threshold) values) (fun _ _ _ => by positivity)).trans bound)
  apply sum_le_sum
  intro value member
  have less := (mem_filter.mp member).2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← neg_sq (hits value - center), neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr separate.le) (by linarith) 2

end Jacobsthal.Denominator
