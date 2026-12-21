-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalGrouped
public import JacobsthalOmegaMoment

@[expose] public section

open Finset Real

noncomputable section

namespace Jacobsthal.Square

def load (chosen : Finset ℕ) := ∑ prime ∈ poolOf chosen, (prime : ℝ)⁻¹

def cost (degree : ℕ) : ℝ := 4 ^ degree + 4 * degree

theorem coefficient_bound {chosen : Finset ℕ} (free : ∀ divisor ∈ chosen, Squarefree divisor)
    (part : Finset ℕ) : |coefficient chosen part| ≤ 4 ^ part.card * exp (4 * load chosen) := by
  have pairBound := pair_estimate part (weight chosen) (fun sub _ => weight_bound free sub)
  change |coefficient chosen part| ≤ (4 : ℝ) ^ part.card * exp (2 * load chosen) ^ 2 at pairBound
  rw [← exp_nat_mul] at pairBound
  convert pairBound using 3
  push_cast
  ring

theorem coefficient_moment {chosen : Finset ℕ} (free : ∀ divisor ∈ chosen, Squarefree divisor)
    (family : Finset (Finset ℕ)) (degree : ℕ) {top : ℝ} (nonneg : 0 ≤ top)
    (inside : ∀ part ∈ family, part ⊆ poolOf chosen)
    (short : ∀ part ∈ family, (∏ prime ∈ part, (prime : ℝ)) ≤ top) :
    (∑ part ∈ family, |coefficient chosen part| ^ degree) ≤
      top * exp (cost degree * load chosen) := by
  have omegaBound := omega_moment (poolOf chosen) family nonneg
    (by positivity : 0 ≤ (4 : ℝ) ^ degree) (fun _ member => (pool_prime member).pos) inside short
  calc
    _ ≤ (∑ part ∈ family, ((4 : ℝ) ^ degree) ^ part.card) * exp (4 * load chosen) ^ degree := by
      rw [sum_mul]
      apply sum_le_sum
      intro part _
      refine (pow_le_pow_left₀ (abs_nonneg _) (coefficient_bound free part) degree).trans_eq ?_
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right omegaBound (by positivity :
        0 ≤ exp (4 * load chosen) ^ degree)).trans_eq ?_
      rw [← exp_nat_mul, mul_assoc, ← exp_add]
      unfold cost load
      congr 2
      ring

theorem pool_load {chosen : Finset ℕ} {bound : ℝ} (large : 1 ≤ bound)
    (small : ∀ divisor ∈ chosen, log divisor ≤ bound) :
    load chosen ≤ log bound + Erdos970.Mertens.M + Mertens.constant := by
  have inside : poolOf chosen ⊆ Mertens.through bound := by
    intro prime member
    obtain ⟨divisor, present, factors⟩ := mem_biUnion.mp member
    have isPrime := Nat.prime_of_mem_primeFactors factors
    exact Mertens.through_mem.mpr ⟨isPrime, (log_le_log (Nat.cast_pos.mpr isPrime.pos)
      (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors factors))).trans (small divisor present)⟩
  have comparison := sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ => (1 : ℝ) / prime)
    inside (fun _ _ _ => by positivity)
  simp only [one_div] at comparison
  have upper := (abs_le.mp (Mertens.cumulative large)).2
  simp only [one_div] at upper
  unfold load
  linarith only [comparison, upper, div_le_self Mertens.constant_nonneg large]

end Jacobsthal.Square
