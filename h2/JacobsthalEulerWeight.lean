-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPairing

@[expose] public section

open Finset

namespace Jacobsthal.Square

def poolOf (chosen : Finset ℕ) := chosen.biUnion Nat.primeFactors

noncomputable def weight (chosen part : Finset ℕ) : ℝ :=
  sign part * ∑ divisor ∈ chosen with part ⊆ divisor.primeFactors, (divisor.totient : ℝ)⁻¹

theorem factors_subset_pool {chosen : Finset ℕ} {divisor : ℕ} (member : divisor ∈ chosen) :
    divisor.primeFactors ⊆ poolOf chosen :=
  fun _ inside ↦ mem_biUnion.mpr ⟨divisor, member, inside⟩

theorem pool_prime {chosen : Finset ℕ} {prime : ℕ} (member : prime ∈ poolOf chosen) :
    prime.Prime := by
  obtain ⟨_, _, inside⟩ := mem_biUnion.mp member
  exact Nat.prime_of_mem_primeFactors inside

theorem weight_zero {chosen part : Finset ℕ} (outside : ¬part ⊆ poolOf chosen) :
    weight chosen part = 0 := by
  have empty : chosen.filter (fun divisor ↦ part ⊆ divisor.primeFactors) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro divisor member
    obtain ⟨inside, included⟩ := mem_filter.mp member
    exact outside (included.trans (factors_subset_pool inside))
  rw [weight, empty, sum_empty, mul_zero]

private theorem shifted_nonneg {prime : ℕ} (isPrime : prime.Prime) :
    0 ≤ ((prime : ℝ) - 1)⁻¹ :=
  inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast isPrime.one_le))

private theorem forced_factor {part : Finset ℕ} {divisor : ℕ}
    (free : Squarefree divisor) (included : part ⊆ divisor.primeFactors) :
    |sign part| * (divisor.totient : ℝ)⁻¹ =
      (∏ prime ∈ part, (1 + ((prime : ℝ) - 1)⁻¹)) *
        ∏ prime ∈ divisor.primeFactors \ part, ((prime : ℝ) - 1)⁻¹ := by
  have absolute : |sign part| = ∏ prime ∈ part, (prime : ℝ) := by
    rw [sign, Finset.abs_prod]
    exact prod_congr rfl fun prime _ ↦ by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg prime)]
  have factor : (∏ prime ∈ part, (prime : ℝ)) * (∏ prime ∈ part, ((prime : ℝ) - 1)⁻¹) =
      ∏ prime ∈ part, (1 + ((prime : ℝ) - 1)⁻¹) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro prime member
    have high : 1 < (prime : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (included member)).one_lt
    have cancel := mul_inv_cancel₀ (sub_pos.mpr high).ne'
    rw [sub_mul, one_mul] at cancel
    linarith only [cancel]
  rw [absolute, phi_prod free, ← prod_inv_distrib, ← prod_sdiff included,
    mul_comm (∏ prime ∈ divisor.primeFactors \ part, ((prime : ℝ) - 1)⁻¹), ← mul_assoc, factor]

theorem weight_product {chosen : Finset ℕ} (free : ∀ divisor ∈ chosen, Squarefree divisor)
    {part : Finset ℕ} (inside : part ⊆ poolOf chosen) :
    |weight chosen part| ≤ ∏ prime ∈ poolOf chosen, (1 + ((prime : ℝ) - 1)⁻¹) := by
  let selected := chosen.filter fun divisor ↦ part ⊆ divisor.primeFactors
  let rest := fun divisor : ℕ ↦ divisor.primeFactors \ part
  have injective : Set.InjOn rest (↑selected : Set ℕ) := by
    intro first firstMem second secondMem equal
    obtain ⟨firstIn, firstSub⟩ := mem_filter.mp firstMem
    obtain ⟨secondIn, secondSub⟩ := mem_filter.mp secondMem
    have same : first.primeFactors = second.primeFactors := by
      calc
        _ = rest first ∪ part := (sdiff_union_of_subset firstSub).symm
        _ = rest second ∪ part := by rw [equal]
        _ = _ := sdiff_union_of_subset secondSub
    calc
      first = ∏ prime ∈ first.primeFactors, prime :=
        (Nat.prod_primeFactors_of_squarefree (free first firstIn)).symm
      _ = second := by rw [same, Nat.prod_primeFactors_of_squarefree (free second secondIn)]
  have support : selected.image rest ⊆ (poolOf chosen \ part).powerset := by
    intro tail member
    obtain ⟨divisor, present, rfl⟩ := mem_image.mp member
    apply mem_powerset.mpr
    intro prime member
    obtain ⟨included, outside⟩ := mem_sdiff.mp member
    exact mem_sdiff.mpr ⟨factors_subset_pool (mem_filter.mp present).1 included, outside⟩
  have nonneg : 0 ≤ ∏ prime ∈ part, (1 + ((prime : ℝ) - 1)⁻¹) :=
    prod_nonneg fun _ member ↦ add_nonneg zero_le_one (shifted_nonneg (pool_prime (inside member)))
  have positive : 0 ≤ ∑ divisor ∈ selected, (divisor.totient : ℝ)⁻¹ :=
    sum_nonneg fun _ _ ↦ by positivity
  change |sign part * ∑ divisor ∈ selected, (divisor.totient : ℝ)⁻¹| ≤ _
  rw [abs_mul, abs_of_nonneg positive, mul_sum, ← prod_sdiff inside,
    mul_comm (∏ prime ∈ poolOf chosen \ part, (1 + ((prime : ℝ) - 1)⁻¹))]
  calc
    _ = (∏ prime ∈ part, (1 + ((prime : ℝ) - 1)⁻¹)) *
        ∑ tail ∈ selected.image rest, ∏ prime ∈ tail, ((prime : ℝ) - 1)⁻¹ := by
      rw [sum_image injective, mul_sum]
      apply sum_congr rfl
      intro divisor present
      obtain ⟨member, included⟩ := mem_filter.mp present
      exact forced_factor (free divisor member) included
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ nonneg
      rw [prod_one_add]
      apply sum_le_sum_of_subset_of_nonneg support
      intro tail member _
      exact prod_nonneg fun _ primeMem ↦ shifted_nonneg (pool_prime
        (mem_sdiff.mp ((mem_powerset.mp member) primeMem)).1)

theorem pool_product_bound (chosen : Finset ℕ) :
    (∏ prime ∈ poolOf chosen, (1 + ((prime : ℝ) - 1)⁻¹)) ≤
      Real.exp (2 * ∑ prime ∈ poolOf chosen, (prime : ℝ)⁻¹) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun _ member ↦ add_nonneg zero_le_one (shifted_nonneg (pool_prime member))) ?_
  intro prime member
  have high : 2 ≤ (prime : ℝ) := by exact_mod_cast (pool_prime member).two_le
  have bound : ((prime : ℝ) - 1)⁻¹ ≤ 2 * (prime : ℝ)⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [high]
  linarith only [bound, Real.add_one_le_exp (2 * (prime : ℝ)⁻¹)]

theorem weight_bound {chosen : Finset ℕ} (free : ∀ divisor ∈ chosen, Squarefree divisor)
    (part : Finset ℕ) :
    |weight chosen part| ≤ Real.exp (2 * ∑ prime ∈ poolOf chosen, (prime : ℝ)⁻¹) := by
  by_cases inside : part ⊆ poolOf chosen
  · exact (weight_product free inside).trans (pool_product_bound chosen)
  rw [weight_zero inside, abs_zero]
  exact (Real.exp_pos _).le

end Jacobsthal.Square
