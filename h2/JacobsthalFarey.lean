-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalDyadic
public import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.WeightedFareySieve

@[expose] public section

open Finset AnalyticNumberTheory.SieveMethods AnalyticNumberTheory.AnalyticTools
  Jacobsthal.Signed.Boundary

namespace Jacobsthal.Spectrum

noncomputable def fareyFactor : ℝ := 1 + 4 * (weightedHilbertConstant / Real.pi)

theorem fareyFactor_pos : 0 < fareyFactor := by
  unfold fareyFactor
  positivity [weightedHilbertConstant_pos]

private theorem cost_bound {length start prime : ℕ} (short : length ≤ start ^ 2)
    (below : prime ≤ 2 * start) :
    fareySieveCost length (2 * start) prime ≤ fareyFactor * (start : ℝ) ^ 2 := by
  have ratio := div_pos weightedHilbertConstant_pos Real.pi_pos
  have low : (length : ℝ) ≤ (start : ℝ) ^ 2 := by exact_mod_cast short
  have high : (prime : ℝ) ≤ 2 * (start : ℝ) := by exact_mod_cast below
  have scaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high ratio.le)
    (show 0 ≤ 2 * (start : ℝ) by positivity)
  unfold fareySieveCost fareyFactor
  push_cast
  linarith only [low, scaled]

theorem frequencies (weight : ℕ → ℂ) {length start : ℕ} (positive : 0 < start)
    (short : length ≤ start ^ 2) :
    (∑ prime ∈ block start, ∑ freq ∈ (range prime).filter (fun freq => Nat.Coprime freq prime),
      ‖trigPoly weight 0 length ((freq : ℝ) / prime)‖ ^ 2) ≤
      (fareyFactor * (start : ℝ) ^ 2) * ∑ point ∈ Ioc 0 length, ‖weight point‖ ^ 2 := by
  have sieve := weighted_farey_large_sieve weight 0 length (2 * start) (by omega)
  rw [zero_add] at sieve
  have included : block start ⊆ Icc 1 (2 * start) := by
    intro prime member
    obtain ⟨_, below, isPrime⟩ := mem_block.mp member
    exact mem_Icc.mpr ⟨isPrime.one_le, below⟩
  have factor := mul_nonneg fareyFactor_pos.le (sq_nonneg (start : ℝ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sieve factor)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg included ?_)
  · refine sum_le_sum fun prime member => ?_
    obtain ⟨_, below, isPrime⟩ := mem_block.mp member
    have costPos : 0 < fareySieveCost length (2 * start) prime := by
      unfold fareySieveCost
      positivity [weightedHilbertConstant_pos, isPrime.pos]
    rw [mul_sum]
    refine sum_le_sum fun freq _ => ?_
    rw [← mul_div_assoc, le_div_iff₀ costPos]
    exact (mul_le_mul_of_nonneg_left (cost_bound short below) (sq_nonneg _)).trans_eq
      (mul_comm _ _)
  · intro modulus _ _
    have cost : 0 ≤ fareySieveCost length (2 * start) modulus := by
      unfold fareySieveCost
      positivity [weightedHilbertConstant_pos]
    exact mul_nonneg factor (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) cost)

end Jacobsthal.Spectrum
