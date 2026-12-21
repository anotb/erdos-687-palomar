-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalSieve
public import Mathlib.RingTheory.Radical.NatInt

@[expose] public section

open Finset

namespace Jacobsthal.Denominator

def rad (value : ℕ) := ∏ prime ∈ value.primeFactors, prime

theorem rad_squarefree (value : ℕ) : Squarefree (rad value) :=
  by
    simpa only [rad, Nat.radical_eq_prod_primeFactors] using
      UniqueFactorizationMonoid.squarefree_radical (a := value)

theorem rad_dvd (value : ℕ) : rad value ∣ value := Nat.prod_primeFactors_dvd value

theorem rad_prime {value prime : ℕ} (pos : 0 < value) (pr : prime.Prime)
    (divides : prime ∣ value) : prime ∣ rad value :=
  dvd_prod_of_mem id (pr.mem_primeFactors divides pos.ne')

private def smooth (bound : ℕ) (primes : Finset ℕ) :=
  (Icc 1 bound).filter fun value ↦ value.primeFactors ⊆ primes

private theorem scaled_mem {value divisor bound : ℕ} {primes : Finset ℕ}
    (pos : 0 < value) (small : value ≤ bound) (divides : divisor ∣ value)
    (support : value.primeFactors ⊆ primes) :
    value ∈ (smooth bound primes).image (fun factor ↦ divisor * factor) := by
  obtain ⟨factor, product⟩ := divides
  have part : factor ∣ value := by rw [product]; exact dvd_mul_left _ _
  exact mem_image.mpr ⟨factor, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos part pos,
    (Nat.le_of_dvd pos part).trans small⟩, (Nat.primeFactors_mono part pos.ne').trans support⟩,
    product.symm⟩

private theorem scaled_sum {values source : Finset ℕ} {divisor : ℕ} (pos : 0 < divisor)
    (inside : values ⊆ source.image (fun factor ↦ divisor * factor)) :
    ∑ value ∈ values, (value : ℝ)⁻¹ ≤ (divisor : ℝ)⁻¹ * ∑ factor ∈ source, (factor : ℝ)⁻¹ := by
  refine (sum_le_sum_of_subset_of_nonneg (f := fun value : ℕ ↦ (value : ℝ)⁻¹)
    inside (fun _ _ _ ↦ by positivity)).trans_eq ?_
  rw [sum_image (mul_right_injective₀ pos.ne').injOn, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [Nat.cast_mul, mul_inv]

private theorem smooth_bound (bound : ℕ) (primes : Finset ℕ)
    (valid : ∀ prime ∈ primes, Nat.Prime prime) :
    (∏ prime ∈ primes, (1 - (prime : ℝ)⁻¹)) *
      (∑ value ∈ smooth bound primes, (value : ℝ)⁻¹) ≤ 1 := by
  induction primes using Finset.induction_on with
  | empty =>
    have inside : smooth bound ∅ ⊆ {1} := by
      intro value member
      obtain ⟨rangeMem, support⟩ := mem_filter.mp member
      have pos : 0 < value := (mem_Icc.mp rangeMem).1
      exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp (subset_empty.mp support)).resolve_left
        pos.ne')
    rw [prod_empty, one_mul]
    exact (sum_le_sum_of_subset_of_nonneg (f := fun value : ℕ ↦ (value : ℝ)⁻¹)
      inside (fun _ _ _ ↦ by positivity)).trans_eq (by simp)
  | @insert prime rest fresh previous =>
    have isPrime := valid prime (mem_insert_self _ _)
    have remaining : ∀ other ∈ rest, Nat.Prime other := fun _ member ↦
      valid _ (mem_insert_of_mem member)
    have nonnegative : 0 ≤ ∏ other ∈ rest, (1 - (other : ℝ)⁻¹) := by
      refine prod_nonneg fun other member ↦ sub_nonneg.mpr (inv_lt_one_of_one_lt₀ ?_).le
      exact_mod_cast (remaining other member).one_lt
    let full := smooth bound (insert prime rest)
    have multiples : full.filter (fun value ↦ prime ∣ value) ⊆
        full.image (fun factor ↦ prime * factor) := by
      intro value member
      obtain ⟨present, divides⟩ := mem_filter.mp member
      obtain ⟨rangeMem, support⟩ := mem_filter.mp present
      obtain ⟨pos, small⟩ := mem_Icc.mp rangeMem
      exact scaled_mem pos small divides support
    have others : full.filter (fun value ↦ ¬prime ∣ value) ⊆ smooth bound rest := by
      intro value member
      obtain ⟨present, avoids⟩ := mem_filter.mp member
      obtain ⟨rangeMem, support⟩ := mem_filter.mp present
      refine mem_filter.mpr ⟨rangeMem, fun other divides ↦ ?_⟩
      rcases mem_insert.mp (support divides) with rfl | kept
      · exact (avoids (Nat.dvd_of_mem_primeFactors divides)).elim
      · exact kept
    have split := sum_filter_add_sum_filter_not full (fun value ↦ prime ∣ value)
      (fun value ↦ (value : ℝ)⁻¹)
    have smaller := sum_le_sum_of_subset_of_nonneg (f := fun value : ℕ ↦ (value : ℝ)⁻¹)
      others (fun _ _ _ ↦ by positivity)
    rw [prod_insert fresh, mul_comm (1 - (prime : ℝ)⁻¹), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ nonnegative) (previous remaining)
    change (1 - (prime : ℝ)⁻¹) * (∑ value ∈ full, (value : ℝ)⁻¹) ≤ _
    linarith only [split, smaller, scaled_sum isPrime.pos multiples]

theorem radical_bound (values : Finset ℕ) (positive : ∀ value ∈ values, 0 < value) :
    (∑ value ∈ values, (value : ℝ)⁻¹) ≤ ∑ divisor ∈ values.image rad, (divisor.totient : ℝ)⁻¹ := by
  have maps : ∀ value ∈ values, rad value ∈ values.image rad := fun _ ↦ mem_image_of_mem rad
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro divisor present
  have pos : 0 < divisor := by
    obtain ⟨value, _, rfl⟩ := mem_image.mp present
    exact Nat.pos_of_ne_zero (rad_squarefree value).ne_zero
  have inside : values.filter (fun value ↦ rad value = divisor) ⊆
      (smooth (values.sup id) divisor.primeFactors).image (fun factor ↦ divisor * factor) := by
    intro value member
    obtain ⟨listed, same⟩ := mem_filter.mp member
    have divides : divisor ∣ value := by rw [← same]; exact rad_dvd value
    refine scaled_mem (positive value listed) (Finset.le_sup (f := id) listed) divides ?_
    intro prime belongs
    have pr := Nat.prime_of_mem_primeFactors belongs
    refine pr.mem_primeFactors ?_ pos.ne'
    rw [← same]
    exact rad_prime (positive value listed) pr (Nat.dvd_of_mem_primeFactors belongs)
  refine (scaled_sum pos inside).trans ?_
  have formula : (divisor.totient : ℝ) =
      (divisor : ℝ) * ∏ prime ∈ divisor.primeFactors, (1 - (prime : ℝ)⁻¹) := by
    simpa using congrArg (fun amount : ℚ ↦ (amount : ℝ)) (Nat.totient_eq_mul_prod_factors divisor)
  have totientPos : 0 < (divisor.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr pos)
  have divisorPos : 0 < (divisor : ℝ) := Nat.cast_pos.mpr pos
  rw [← one_div (divisor.totient : ℝ), le_div_iff₀ totientPos, formula, mul_mul_mul_comm,
    inv_mul_cancel₀ divisorPos.ne', one_mul, mul_comm]
  exact smooth_bound _ _ (fun _ member ↦ Nat.prime_of_mem_primeFactors member)

end Jacobsthal.Denominator
