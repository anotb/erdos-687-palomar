-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPanelGain

@[expose] public section

open Finset
open scoped Classical

namespace Jacobsthal.Square

noncomputable def fiber (width : ℕ) (table : ℕ → ℕ) (prime : ℕ) :=
  (range width).filter fun point => point % prime = table prime % prime

theorem sieve_compare {width prime : ℕ} {table : ℕ → ℕ} (isPrime : prime.Prime)
    (weight : ℕ → ℝ) (amount : ℝ)
    (fixed : ∀ point ∈ fiber width table prime,
      (∀ small : ℕ, small.Prime → small < prime → point % small ≠ table small % small) →
      weight point = amount) :
    amount ^ 2 * Buchstab.removed width table prime ≤
      ∑ point ∈ fiber width table prime, weight point ^ 2 := by
  let selected := forbiddenFiber (Buchstab.survivors width table prime) table prime
  have inside : selected ⊆ fiber width table prime := by
    intro point member
    obtain ⟨survives, hit⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨(mem_filter.mp survives).1, hit⟩
  have size : Buchstab.removed width table prime = selected.card := by
    rw [Buchstab.removed, ite_eq_left isPrime, ← Buchstab.projection_eq width table prime isPrime,
      fiberProjection_card]
  calc
    _ = ∑ _point ∈ selected, amount ^ 2 := by rw [size, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ point ∈ selected, weight point ^ 2 := by
      refine sum_congr rfl fun point member => ?_
      rw [fixed point (inside member) (mem_filter.mp (mem_filter.mp member).1).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => sq_nonneg _)

end Jacobsthal.Square
