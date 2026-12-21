-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalCharacter
public import Mathlib.RingTheory.Radical.NatInt
public import JacobsthalBase

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Character.Profile

variable (profile : Profile)

theorem missing_lcm :
    profile.denominator * profile.missing = Nat.lcm profile.denominator profile.conductor := by
  rw [missing, Nat.gcd_comm, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), Nat.lcm_eq_mul_div]

theorem missing_dvd_iff (positive : 0 < profile.denominator) (product : ℕ) :
    profile.conductor ∣ profile.denominator * product ↔ profile.missing ∣ product := by
  constructor
  · intro divides
    apply Nat.dvd_of_mul_dvd_mul_left positive
    rw [profile.missing_lcm, Nat.lcm_dvd_iff]
    exact ⟨Nat.dvd_mul_right _ _, divides⟩
  · intro divides
    apply dvd_trans (Nat.dvd_lcm_right profile.denominator profile.conductor)
    rw [← profile.missing_lcm]
    exact Nat.mul_dvd_mul_left _ divides

theorem trigger (positive : 0 < profile.denominator) {part : Finset ℕ}
    (primes : ∀ prime ∈ part, Nat.Prime prime) :
    profile.conductor ∣ profile.denominator * ∏ prime ∈ part, prime ↔
      Squarefree profile.missing ∧ profile.missing.primeFactors ⊆ part := by
  obtain ⟨nonzero, factors⟩ := prime_set_product primes
  rw [profile.missing_dvd_iff positive]
  constructor
  · intro divides
    have square := UniqueFactorizationMonoid.squarefree_radical (a := ∏ prime ∈ part, prime)
    rw [Nat.radical_eq_prod_primeFactors, factors] at square
    exact ⟨square.squarefree_of_dvd divides, factors ▸ Nat.primeFactors_mono divides nonzero⟩
  · rintro ⟨square, included⟩
    have criterion := Nat.prod_primeFactors_dvd_iff (n := profile.missing) nonzero
    rw [Nat.prod_primeFactors_of_squarefree square, factors] at criterion
    exact criterion.mpr included

def correction (side : Bool) (value : ℕ) (primes : Finset ℕ) : ℝ :=
  (if profile.positiveSign side value then 1 else -1) *
    (∑ part ∈ primes.powerset with profile.conductor ∣ profile.denominator * ∏ prime ∈ part, prime,
      (-1 : ℝ) ^ part.card * ∏ prime ∈ part, profile.density value prime)

theorem correction_eq (side : Bool) (value : ℕ) (positive : 0 < profile.denominator)
    {primes : Finset ℕ} (valid : ∀ prime ∈ primes, Nat.Prime prime)
    (regular : ∀ prime ∈ primes, 1 - profile.density value prime ≠ 0)
    (support : ∀ prime : ℕ, prime.Prime → prime ∉ primes → profile.density value prime = 0) :
    profile.correction side value primes /
      (∏ prime ∈ primes, (1 - profile.density value prime)) = profile.coefficient side value := by
  have criterion :
      (primes.powerset.filter fun part =>
        profile.conductor ∣ profile.denominator * ∏ prime ∈ part, prime) =
      (primes.powerset.filter fun part =>
        Squarefree profile.missing ∧ profile.missing.primeFactors ⊆ part) := by
    ext part
    rw [mem_filter, mem_filter, and_congr_right_iff]
    exact fun member => profile.trigger positive fun prime present =>
      valid prime (mem_powerset.mp member present)
  rw [correction, criterion, coefficient]
  by_cases square : Squarefree profile.missing
  · simp only [square, true_and, ite_true]
    by_cases included : profile.missing.primeFactors ⊆ primes
    · rw [mul_div_assoc, forced_intersections included _ regular, signed]
      unfold factor
      ring
    · obtain ⟨prime, required, absent⟩ := Finset.not_subset.mp included
      have zero : profile.factor value prime = 0 := by
        rw [factor, support prime (Nat.prime_of_mem_primeFactors required) absent, zero_div]
      have empty : (primes.powerset.filter fun part => profile.missing.primeFactors ⊆ part) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro part member
        exact absent (mem_powerset.mp (mem_filter.mp member).1 ((mem_filter.mp member).2 required))
      rw [empty, sum_empty, prod_eq_zero required zero, mul_zero, zero_div, mul_zero]
  · simp [square]

end Jacobsthal.Character.Profile
