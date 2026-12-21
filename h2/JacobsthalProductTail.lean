-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Narrowed Mathlib imports for the Windows build.
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

open Finset Real

namespace Jacobsthal

theorem reciprocal_family_le (primes : Finset ℕ) (order : ℕ)
    (lower : ∀ prime ∈ primes, 2 ≤ prime) (family : Finset (Finset ℕ))
    (contained : family ⊆ primes.powerset)
    (large : ∀ subset ∈ family, order ≤ subset.card) :
    (∑ subset ∈ family, ∏ prime ∈ subset, (1 : ℝ) / prime) ≤
      (1 / 100 : ℝ) ^ order * exp (100 * ∑ prime ∈ primes, (1 : ℝ) / prime) := by
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ ∑ subset ∈ family, ∏ prime ∈ subset, (100 : ℝ) * (1 / prime) := by
      refine sum_le_sum fun subset present => ?_
      rw [prod_mul_distrib, prod_const, mul_comm]
      apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (large subset present))
      refine prod_nonneg fun prime member => ?_
      have bound := lower prime (mem_powerset.mp (contained present) member)
      exact (one_div_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) bound))).le
    _ ≤ ∑ subset ∈ primes.powerset, ∏ prime ∈ subset, (100 : ℝ) * (1 / prime) := by
      refine sum_le_sum_of_subset_of_nonneg contained fun subset _ _ => ?_
      exact prod_nonneg fun prime _ => by positivity
    _ ≤ _ := by
      rw [← prod_one_add, mul_sum]
      exact prod_one_add_le_exp_sum primes fun prime => by positivity

theorem powersetCard_reciprocal_le (primes : Finset ℕ) (order : ℕ)
    (lower : ∀ prime ∈ primes, 2 ≤ prime) :
    (∑ subset ∈ primes.powersetCard order, ∏ prime ∈ subset, (1 : ℝ) / prime) ≤
      (1 / 100 : ℝ) ^ order * exp (100 * ∑ prime ∈ primes, (1 : ℝ) / prime) := by
  refine reciprocal_family_le primes order lower _ (fun subset present => ?_)
    (fun subset present => ?_)
  · exact mem_powerset.mpr (mem_powersetCard.mp present).1
  · exact (mem_powersetCard.mp present).2.ge

theorem product_tail_le (primes : Finset ℕ) (order : ℕ)
    (lower : ∀ prime ∈ primes, 2 ≤ prime) :
    |(∏ prime ∈ primes, (1 - 1 / (prime : ℝ))) -
      ∑ subset ∈ primes.powerset with subset.card < order,
        (-1 : ℝ) ^ subset.card * ∏ prime ∈ subset, (1 : ℝ) / prime| ≤
      (1 / 100 : ℝ) ^ order * exp (100 * ∑ prime ∈ primes, (1 : ℝ) / prime) := by
  have expand : (∏ prime ∈ primes, (1 - 1 / (prime : ℝ))) =
      ∑ subset ∈ primes.powerset,
        (-1 : ℝ) ^ subset.card * ∏ prime ∈ subset, (1 : ℝ) / prime := by
    simp only [sub_eq_add_neg, prod_one_add, prod_neg]
  rw [expand, ← sum_filter_add_sum_filter_not primes.powerset
    (fun subset => subset.card < order), add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum ?_) (reciprocal_family_le primes order lower _
    (filter_subset _ _) (fun subset present => not_lt.mp (mem_filter.mp present).2))
  intro subset _
  have nonneg : 0 ≤ ∏ prime ∈ subset, (1 : ℝ) / prime :=
    prod_nonneg fun prime _ => by positivity
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg nonneg]

end Jacobsthal
