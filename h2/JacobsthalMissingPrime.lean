-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalEulerWeight
public import Mathlib.RingTheory.Radical.NatInt

@[expose] public section

open Finset

namespace Jacobsthal.Square

def modulus (part : Finset ℕ) : ℕ := ∏ prime ∈ part, prime

theorem modulus_dvd {left right : ℕ} {part : Finset ℕ}
    (inside : part ⊆ left.primeFactors ∪ right.primeFactors) :
    modulus part ∣ left * right := by
  by_cases zero : left * right = 0
  · rw [zero]
    exact dvd_zero _
  obtain ⟨leftNonzero, rightNonzero⟩ := mul_ne_zero_iff.mp zero
  rw [← Nat.primeFactors_mul leftNonzero rightNonzero] at inside
  exact (prod_dvd_prod_of_subset _ _ (fun prime => prime) inside).trans
    (Nat.prod_primeFactors_dvd (left * right))

theorem missing_dvd {left right prime : ℕ} {part : Finset ℕ}
    (inside : part ⊆ left.primeFactors ∪ right.primeFactors)
    (member : prime ∈ left.primeFactors ∪ right.primeFactors) (fresh : prime ∉ part) :
    prime * modulus part ∣ left * right := by
  have larger : insert prime part ⊆ left.primeFactors ∪ right.primeFactors := by
    intro other present
    rcases mem_insert.mp present with rfl | included
    · exact member
    · exact inside included
  simpa only [modulus, prod_insert fresh] using modulus_dvd larger

theorem modulus_pos {chosen part : Finset ℕ} (inside : part ⊆ poolOf chosen) :
    0 < modulus part :=
  prod_pos fun _ member => (pool_prime (inside member)).pos

theorem modulus_factors {chosen part : Finset ℕ} (inside : part ⊆ poolOf chosen) :
    (modulus part).primeFactors = part :=
  Nat.primeFactors_prod fun _ member => pool_prime (inside member)

theorem modulus_free {chosen part : Finset ℕ} (inside : part ⊆ poolOf chosen) :
    Squarefree (modulus part) := by
  have free := UniqueFactorizationMonoid.squarefree_radical (a := modulus part)
  rw [Nat.radical_eq_prod_primeFactors, modulus_factors inside] at free
  exact free

end Jacobsthal.Square
