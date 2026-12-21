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

open Finset

namespace Jacobsthal.Page

theorem truncated_error (primes : Finset ℕ) (order : ℕ) (actual model : Finset ℕ → ℝ)
    (total : ℝ)
    (trunc : |(∑ part ∈ primes.powerset with part.card < order,
      (-1 : ℝ) ^ part.card * actual part) - total| ≤
        ∑ part ∈ primes.powersetCard order, actual part) :
    |total - ∑ part ∈ primes.powerset, (-1 : ℝ) ^ part.card * model part| ≤
      2 * (∑ part ∈ primes.powerset with part.card ≤ order, |actual part - model part|) +
      2 * (∑ part ∈ primes.powerset with order ≤ part.card, |model part|) := by
  let below := primes.powerset.filter fun part => part.card < order
  let through := primes.powerset.filter fun part => part.card ≤ order
  let above := primes.powerset.filter fun part => order ≤ part.card
  let sign := fun part : Finset ℕ => (-1 : ℝ) ^ part.card
  let first := ∑ part ∈ below, sign part * actual part
  let second := ∑ part ∈ below, sign part * model part
  let full := ∑ part ∈ primes.powerset, sign part * model part
  let errors := ∑ part ∈ through, |actual part - model part|
  let tail := ∑ part ∈ above, |model part|
  have boundary : (∑ part ∈ primes.powersetCard order, actual part) ≤ errors + tail := by
    have included : primes.powersetCard order ⊆ through := by
      intro part member
      obtain ⟨inside, equal⟩ := mem_powersetCard.mp member
      exact mem_filter.mpr ⟨mem_powerset.mpr inside, equal.le⟩
    have retained : primes.powersetCard order ⊆ above := by
      intro part member
      obtain ⟨inside, equal⟩ := mem_powersetCard.mp member
      exact mem_filter.mpr ⟨mem_powerset.mpr inside, equal.ge⟩
    calc
      _ ≤ ∑ part ∈ primes.powersetCard order, (|actual part - model part| + |model part|) := by
        refine sum_le_sum fun part _ => ?_
        linarith only [le_abs_self (actual part - model part), le_abs_self (model part)]
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (sum_le_sum_of_subset_of_nonneg included fun _ _ _ => abs_nonneg _)
          (sum_le_sum_of_subset_of_nonneg retained fun _ _ _ => abs_nonneg _)
  have initial : |total - first| ≤ errors + tail := by
    rw [abs_sub_comm]
    exact trunc.trans boundary
  have comparison : |first - second| ≤ errors := by
    have included : below ⊆ through := by
      intro part member
      obtain ⟨inside, strict⟩ := mem_filter.mp member
      exact mem_filter.mpr ⟨inside, strict.le⟩
    unfold first second
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [← mul_sub, sign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact sum_le_sum_of_subset_of_nonneg included fun _ _ _ => abs_nonneg _
  have remainder : |second - full| ≤ tail := by
    have split : second + (∑ part ∈ above, sign part * model part) = full := by
      simpa only [second, below, above, full, not_lt] using
        sum_filter_add_sum_filter_not primes.powerset (fun part => part.card < order)
          (fun part => sign part * model part)
    rw [abs_sub_comm, ← split, add_sub_cancel_left]
    simpa only [tail, sign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
      abs_sum_le_sum_abs (fun part => sign part * model part) above
  change |total - full| ≤ 2 * errors + 2 * tail
  refine (abs_sub_le total first full).trans ((add_le_add initial
    ((abs_sub_le first second full).trans (add_le_add comparison remainder))).trans_eq ?_)
  ring

end Jacobsthal.Page
