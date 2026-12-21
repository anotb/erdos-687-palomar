-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalOrthogonal

@[expose] public section

open Finset

namespace Jacobsthal.Square

def covers (part : Finset ℕ) :=
  (part.powerset ×ˢ part.powerset).filter fun pair ↦ pair.1 ∪ pair.2 = part

theorem covers_card (part : Finset ℕ) : (covers part).card ≤ 4 ^ part.card := by
  unfold covers
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product, card_powerset, ← mul_pow, show (2 : ℕ) * 2 = 4 by decide]

theorem pair_estimate (part : Finset ℕ) (weights : Finset ℕ → ℝ) {bound : ℝ}
    (small : ∀ sub ∈ part.powerset, |weights sub| ≤ bound) :
    |∑ pair ∈ covers part, weights pair.1 * weights pair.2| ≤ (4 : ℝ) ^ part.card * bound ^ 2 := by
  calc
    _ ≤ ∑ pair ∈ covers part, |weights pair.1 * weights pair.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pair ∈ covers part, bound ^ 2 := by
      apply sum_le_sum
      intro pair member
      obtain ⟨first, second⟩ := mem_product.mp (mem_filter.mp member).1
      rw [abs_mul, sq]
      exact mul_le_mul (small _ first) (small _ second) (abs_nonneg _)
        ((abs_nonneg _).trans (small _ first))
    _ = ((covers part).card : ℝ) * bound ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast covers_card part) (sq_nonneg _)

end Jacobsthal.Square
