-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalOrthogonal
public import JacobsthalDiscrepancy

@[expose] public section

open Finset

noncomputable section

namespace Jacobsthal.Square

open Denominator

def pair (left right : Finset ℕ) : (Finset ℕ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ first ∈ left.powerset, ∑ second ∈ right.powerset,
    (sign first * sign second) • LinearMap.proj (first ∪ second)

def square (chosen : Finset ℕ) : (Finset ℕ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ left ∈ chosen, ∑ right ∈ chosen,
    ((left.totient : ℝ)⁻¹ * (right.totient : ℝ)⁻¹) • pair left.primeFactors right.primeFactors

theorem pair_apply (left right : Finset ℕ) (read : Finset ℕ → ℝ) :
    pair left right read = ∑ first ∈ left.powerset, ∑ second ∈ right.powerset,
      sign first * sign second * read (first ∪ second) := by
  simp only [pair, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]

theorem square_apply (chosen : Finset ℕ) (read : Finset ℕ → ℝ) :
    square chosen read = ∑ left ∈ chosen, ∑ right ∈ chosen,
      (left.totient : ℝ)⁻¹ * (right.totient : ℝ)⁻¹ * pair left.primeFactors right.primeFactors read := by
  simp only [square, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem phi_prod {divisor : ℕ} (free : Squarefree divisor) :
    (divisor.totient : ℝ) = ∏ prime ∈ divisor.primeFactors, ((prime : ℝ) - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree free,
    Nat.div_self (Nat.pos_of_ne_zero free.ne_zero), one_mul, Nat.cast_prod]
  apply prod_congr rfl
  intro prime member
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors member).one_le, Nat.cast_one]

theorem square_reference {chosen : Finset ℕ} (free : ∀ divisor ∈ chosen, Squarefree divisor) :
    square chosen reference = mass chosen := by
  rw [square_apply, mass]
  apply sum_congr rfl
  intro left member
  have pos : 0 < (left.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (free left member).ne_zero))
  rw [sum_eq_single_of_mem left member]
  · rw [pair_apply]
    change _ * main left.primeFactors left.primeFactors = _
    rw [orthogonal (fun _ inside => Nat.pos_of_mem_primeFactors inside)
      (fun _ inside => Nat.pos_of_mem_primeFactors inside), ite_eq_left rfl,
      ← phi_prod (free left member), mul_assoc, inv_mul_cancel₀ pos.ne', mul_one]
  intro right other different
  have apart : left.primeFactors ≠ right.primeFactors := by
    intro same
    apply different
    calc
      right = ∏ prime ∈ right.primeFactors, prime := (Nat.prod_primeFactors_of_squarefree (free right other)).symm
      _ = left := by rw [← same, Nat.prod_primeFactors_of_squarefree (free left member)]
  rw [pair_apply]
  change _ * main left.primeFactors right.primeFactors = _
  rw [orthogonal (fun _ inside => Nat.pos_of_mem_primeFactors inside)
    (fun _ inside => Nat.pos_of_mem_primeFactors inside), ite_eq_right apart, mul_zero]

def piece (table : ℕ → ℕ) (point divisor : ℕ) :=
  ∑ part ∈ divisor.primeFactors.powerset, sign part * hit table point part

def sieve (chosen : Finset ℕ) (table : ℕ → ℕ) (point : ℕ) :=
  ∑ divisor ∈ chosen, (divisor.totient : ℝ)⁻¹ * piece table point divisor

theorem pair_hit (left right : ℕ) (table : ℕ → ℕ) (point : ℕ) :
    pair left.primeFactors right.primeFactors (hit table point) =
      piece table point left * piece table point right := by
  rw [pair_apply, piece, piece, sum_mul_sum]
  refine sum_congr rfl fun first _ => sum_congr rfl fun second _ => ?_
  rw [hit_union]
  ring

theorem square_hit (chosen : Finset ℕ) (table : ℕ → ℕ) (point : ℕ) :
    square chosen (hit table point) = sieve chosen table point ^ 2 := by
  rw [square_apply, sieve, sq, sum_mul_sum]
  refine sum_congr rfl fun left _ => sum_congr rfl fun right _ => ?_
  rw [pair_hit]
  ring

end Jacobsthal.Square
