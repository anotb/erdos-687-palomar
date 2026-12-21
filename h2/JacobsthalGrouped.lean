-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEulerWeight
public import JacobsthalPairCount
public import JacobsthalSquare

@[expose] public section

open Finset

noncomputable section

namespace Jacobsthal.Square

def coefficient (chosen part : Finset ℕ) :=
  ∑ factors ∈ covers part, weight chosen factors.1 * weight chosen factors.2

theorem weight_sum (chosen : Finset ℕ) (read : Finset ℕ → ℝ) :
    (∑ part ∈ (poolOf chosen).powerset, weight chosen part * read part) =
      ∑ divisor ∈ chosen, (divisor.totient : ℝ)⁻¹ *
        ∑ part ∈ divisor.primeFactors.powerset, sign part * read part := by
  have expand (part : Finset ℕ) : weight chosen part * read part =
      ∑ divisor ∈ chosen, if part ⊆ divisor.primeFactors then
        (divisor.totient : ℝ)⁻¹ * (sign part * read part) else 0 := by
    rw [weight, ← sum_filter, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro divisor present
  have same : (poolOf chosen).powerset.filter (fun part => part ⊆ divisor.primeFactors) =
      divisor.primeFactors.powerset := by
    ext part
    rw [mem_filter, mem_powerset, mem_powerset, and_iff_right_of_imp]
    exact fun inside => inside.trans (factors_subset_pool present)
  rw [← sum_filter, same, mul_sum]

private theorem grouped_sum (pool : Finset ℕ) (weights read : Finset ℕ → ℝ) :
    (∑ part ∈ pool.powerset, (∑ factors ∈ covers part, weights factors.1 * weights factors.2) *
      read part) = ∑ first ∈ pool.powerset, weights first *
        ∑ second ∈ pool.powerset, weights second * read (first ∪ second) := by
  let pairs := pool.powerset ×ˢ pool.powerset
  let join := fun factors : Finset ℕ × Finset ℕ => factors.1 ∪ factors.2
  have lands : ∀ factors ∈ pairs, join factors ∈ pool.powerset := by
    intro factors member
    obtain ⟨first, second⟩ := mem_product.mp member
    exact mem_powerset.mpr (union_subset (mem_powerset.mp first) (mem_powerset.mp second))
  have same (part : Finset ℕ) (inside : part ∈ pool.powerset) :
      covers part = pairs.filter (fun factors => join factors = part) := by
    ext factors
    simp only [covers, pairs, join, mem_filter, mem_product, mem_powerset]
    constructor
    · rintro ⟨⟨first, second⟩, joined⟩
      exact ⟨⟨first.trans (mem_powerset.mp inside), second.trans (mem_powerset.mp inside)⟩, joined⟩
    · rintro ⟨_, rfl⟩
      exact ⟨⟨subset_union_left, subset_union_right⟩, rfl⟩
  calc
    _ = ∑ factors ∈ pairs, weights factors.1 * weights factors.2 * read (join factors) := by
      rw [← sum_fiberwise_of_maps_to lands]
      apply sum_congr rfl
      intro part member
      rw [same part member, sum_mul]
      exact sum_congr rfl fun factors present => by rw [(mem_filter.mp present).2]
    _ = _ := by
      unfold pairs
      rw [sum_product]
      simp only [join, mul_sum, mul_assoc]

theorem grouped (chosen : Finset ℕ) (read : Finset ℕ → ℝ) :
    (∑ part ∈ (poolOf chosen).powerset, coefficient chosen part * read part) =
      square chosen read := by
  unfold coefficient
  rw [grouped_sum, weight_sum, square_apply]
  apply sum_congr rfl
  intro left _
  have inner (first : Finset ℕ) := weight_sum chosen (fun second => read (first ∪ second))
  simp_rw [inner]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun right _ => ?_
  rw [pair_apply]
  simp only [mul_sum]
  refine sum_congr rfl fun first _ => sum_congr rfl fun second _ => ?_
  ring

end Jacobsthal.Square
