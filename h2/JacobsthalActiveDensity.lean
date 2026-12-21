-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalActive

@[expose] public section

open Finset

namespace Jacobsthal.Page

theorem Family.density_of_divides (family : Family) (data : EndData) (width : ℕ)
    (residue : ℕ → ℕ) (value prime : ℕ) (divides : prime ∣ data.denominator) :
    (family.profile data width residue).density value prime = 1 / (prime : ℝ) := by
  unfold Character.Profile.density
  exact ite_eq_left divides

theorem Family.density_of_pool (family : Family) (data : EndData) (width : ℕ)
    (residue : ℕ → ℕ) (value prime : ℕ)
    (valid : prime ∈ (law data width residue).pool ∧ ¬prime ∣ value) :
    (family.profile data width residue).density value prime = 1 / ((prime : ℝ) - 1) := by
  have outside := ((pool_iff data width residue prime).mp valid.1).2.2.1
  unfold Character.Profile.density
  exact (ite_eq_right outside).trans (ite_eq_left valid)

private theorem totient_density_product {denominator : ℕ} (positive : 0 < denominator) :
    (∏ prime ∈ denominator.primeFactors, (1 - 1 / (prime : ℝ))) =
      (denominator.totient : ℝ) / denominator := by
  have formula : (denominator.totient : ℝ) =
      (denominator : ℝ) * ∏ prime ∈ denominator.primeFactors, (1 - (prime : ℝ)⁻¹) := by
    simpa using congrArg (fun amount : ℚ => (amount : ℝ))
      (Nat.totient_eq_mul_prod_factors denominator)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr positive.ne'), mul_comm]
  simpa only [one_div] using formula.symm

theorem Family.active_product (family : Family) {data : EndData} {width value : ℕ}
    {residue : ℕ → ℕ} (positive : 0 < data.denominator)
    (member : value ∈ (law data width residue).samples) :
    (∏ prime ∈ active data width residue value,
      (1 - (family.profile data width residue).density value prime)) =
      (data.denominator.totient : ℝ) / data.denominator *
        ((law data width residue).mass value * value) := by
  have separate : Disjoint data.denominator.primeFactors
      ((law data width residue).pool.filter fun prime => ¬ prime ∣ value) := by
    refine disjoint_left.mpr fun prime first second => ?_
    exact ((pool_iff data width residue prime).mp (mem_filter.mp second).1).2.2.1
      (Nat.dvd_of_mem_primeFactors first)
  have nonzero : (value : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_filter.mp member).2.1
  rw [active, prod_union separate, Character.Law.mass_eq member, div_mul_cancel₀ _ nonzero,
    ← totient_density_product positive]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro prime belongs
    rw [family.density_of_divides _ _ _ _ _ (Nat.dvd_of_mem_primeFactors belongs)]
  · intro prime belongs
    rw [family.density_of_pool _ _ _ _ _ (mem_filter.mp belongs)]

theorem Family.active_regular (family : Family) {data : EndData} {width value : ℕ}
    {residue : ℕ → ℕ} (nonzero : (∏ prime ∈ active data width residue value,
      (1 - (family.profile data width residue).density value prime)) ≠ 0) :
    ∀ prime ∈ active data width residue value,
      1 - (family.profile data width residue).density value prime ≠ 0 :=
  prod_ne_zero_iff.mp nonzero

theorem Family.active_regular_of_mass (family : Family) {data : EndData} {width value : ℕ}
    {residue : ℕ → ℕ} (positive : 0 < data.denominator)
    (member : value ∈ (law data width residue).samples)
    (nonzero : (law data width residue).mass value ≠ 0) :
    ∀ prime ∈ active data width residue value,
      1 - (family.profile data width residue).density value prime ≠ 0 := by
  apply family.active_regular
  rw [family.active_product positive member]
  exact mul_ne_zero
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr positive).ne')
      (Nat.cast_ne_zero.mpr positive.ne'))
    (mul_ne_zero nonzero (Nat.cast_ne_zero.mpr (mem_filter.mp member).2.1))

theorem Family.intersection_density (family : Family) {data : EndData} {width value : ℕ}
    {residue : ℕ → ℕ} {part : Finset ℕ} (positive : 0 < data.denominator)
    (included : part ⊆ active data width residue value) :
    (∏ prime ∈ part, (family.profile data width residue).density value prime) =
      (data.denominator.totient : ℝ) /
        (Nat.totient (data.denominator * ∏ prime ∈ part, prime) : ℝ) := by
  induction part using Finset.induction_on with
  | empty =>
    have nonzero : (data.denominator.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr positive).ne'
    simp [nonzero]
  | @insert prime rest fresh previous =>
    have listed := included (mem_insert_self prime rest)
    have isPrime := active_prime listed
    have remaining : rest ⊆ active data width residue value :=
      fun _ belongs => included (mem_insert_of_mem belongs)
    rw [prod_insert fresh, prod_insert fresh, previous remaining, mul_left_comm data.denominator prime]
    by_cases divides : prime ∣ data.denominator
    · have hit := dvd_mul_of_dvd_left divides (∏ other ∈ rest, other)
      rw [Nat.totient_mul_of_prime_of_dvd isPrime hit, Nat.cast_mul]
      rw [family.density_of_divides _ _ _ _ _ divides, div_mul_div_comm, one_mul]
    · have valid := mem_filter.mp ((mem_union.mp listed).resolve_left fun belongs =>
        divides (Nat.dvd_of_mem_primeFactors belongs))
      have misses : ¬ prime ∣ ∏ other ∈ rest, other := by
        apply isPrime.prime.not_dvd_finsetProd
        intro other belongs dividesOther
        have same := (Nat.prime_dvd_prime_iff_eq isPrime
          (active_prime (remaining belongs))).mp dividesOther
        exact fresh (same.symm ▸ belongs)
      have outside : ¬ prime ∣ data.denominator * ∏ other ∈ rest, other :=
        fun hit => misses ((isPrime.dvd_mul.mp hit).resolve_left divides)
      rw [Nat.totient_mul_of_prime_of_not_dvd isPrime outside, Nat.cast_mul,
        Nat.cast_sub isPrime.one_le, Nat.cast_one]
      rw [family.density_of_pool _ _ _ _ _ valid, div_mul_div_comm, one_mul]

end Jacobsthal.Page
