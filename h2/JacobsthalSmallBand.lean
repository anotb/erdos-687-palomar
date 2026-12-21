-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSigned

@[expose] public section

open Finset Real
open scoped Classical

namespace Jacobsthal.Signed

theorem small_band {height bottom top : ℝ} (big : 16 ≤ height) (positive : 0 < bottom)
    (margin : 2 * top ≤ height) :
    (∑ prime ∈ band bottom top with childHeight height prime / log prime < 2,
      weight height prime * pointCost (childHeight height prime)) ≤ height ^ 2 * exp (-height / 2) := by
  let selected := (band bottom top).filter fun prime => childHeight height prime / log prime < 2
  have subset : selected ⊆ Ioc 0 ⌊exp (height / 2)⌋₊ := by
    intro prime member
    obtain ⟨isPrime, above, below⟩ := mem_band.mp (mem_filter.mp member).1
    have prime_pos : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
    have lower := zero_lt_one.trans ((one_lt_exp_iff.mpr positive).trans_le (exp_le_exp.mpr above))
    rw [exp_log prime_pos] at lower
    refine mem_Ioc.mpr ⟨Nat.cast_pos.mp lower, Nat.le_floor ?_⟩
    exact (log_le_iff_le_exp prime_pos).mp (by linarith)
  have count : (selected.card : ℝ) ≤ exp (height / 2) := by
    have bound := card_le_card subset
    rw [Nat.card_Ioc, Nat.sub_zero] at bound
    exact (Nat.cast_le.mpr bound).trans (Nat.floor_le (exp_pos _).le)
  calc
    _ = ∑ _prime ∈ selected, pointCost height := by
      refine sum_congr rfl fun prime member => ?_
      obtain ⟨isPrime, _, below⟩ := mem_band.mp (mem_filter.mp member).1
      exact weight_cost isPrime.pos (by linarith)
    _ = (selected.card : ℝ) * pointCost height := by rw [sum_const, nsmul_eq_mul]
    _ ≤ exp (height / 2) * pointCost height :=
      mul_le_mul_of_nonneg_right count (by unfold pointCost; positivity)
    _ = _ := by
      rw [pointCost, mul_div_left_comm, ← exp_sub, show height / 2 - height = -height / 2 by ring]

end Jacobsthal.Signed
