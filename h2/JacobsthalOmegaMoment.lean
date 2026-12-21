-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalDiscrepancy

@[expose] public section

open Real Finset

namespace Jacobsthal.Square

theorem omega_moment (pool : Finset ℕ) (family : Finset (Finset ℕ)) {top base : ℝ}
    (topNonneg : 0 ≤ top) (baseNonneg : 0 ≤ base) (positive : ∀ prime ∈ pool, 0 < prime)
    (inside : ∀ part ∈ family, part ⊆ pool)
    (short : ∀ part ∈ family, (∏ prime ∈ part, (prime : ℝ)) ≤ top) :
    (∑ part ∈ family, base ^ part.card) ≤
      top * Real.exp (base * ∑ prime ∈ pool, (prime : ℝ)⁻¹) := by
  have contained : family ⊆ pool.powerset := fun _ member => mem_powerset.mpr (inside _ member)
  have nonneg (prime : ℕ) : 0 ≤ base * (prime : ℝ)⁻¹ :=
    mul_nonneg baseNonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc
    _ ≤ top * ∑ part ∈ family, ∏ prime ∈ part, base * (prime : ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun part member => ?_
      have productPos : 0 < ∏ prime ∈ part, (prime : ℝ) :=
        prod_pos fun prime present => Nat.cast_pos.mpr (positive prime (inside part member present))
      rw [prod_mul_distrib, prod_const, prod_inv_distrib, ← mul_assoc, ← div_eq_mul_inv,
        le_div_iff₀ productPos, mul_comm (base ^ part.card)]
      exact mul_le_mul_of_nonneg_right (short part member) (pow_nonneg baseNonneg _)
    _ ≤ top * ∑ part ∈ pool.powerset, ∏ prime ∈ part, base * (prime : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ topNonneg
      exact sum_le_sum_of_subset_of_nonneg contained fun _ _ _ =>
        prod_nonneg fun prime _ => nonneg prime
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ topNonneg
      rw [← prod_one_add, mul_sum]
      exact Real.prod_one_add_le_exp_sum pool nonneg

end Jacobsthal.Square
