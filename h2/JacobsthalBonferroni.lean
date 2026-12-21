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
open scoped Classical

namespace Jacobsthal.Bonferroni

private theorem grouped (taken : Finset ℕ) (order : ℕ) :
    (∑ subset ∈ taken.powerset with subset.card < order, (-1 : ℝ) ^ subset.card) =
      ∑ degree ∈ range order, (-1 : ℝ) ^ degree * (taken.card.choose degree : ℝ) := by
  trans ∑ degree ∈ range order,
    ∑ subset ∈ taken.powerset with subset.card = degree, (-1 : ℝ) ^ subset.card
  · simpa only [mem_range] using (sum_fiberwise_eq_sum_filter taken.powerset (range order)
      Finset.card (fun subset => (-1 : ℝ) ^ subset.card)).symm
  · refine sum_congr rfl fun degree _ => ?_
    rw [← card_powersetCard, ← nsmul_eq_mul', ← sum_const]
    refine sum_congr powersetCard_eq_filter.symm fun subset member => ?_
    rw [(mem_powersetCard.mp member).2]

private theorem alternating_bound (amount : ℕ) {order : ℕ} (positive : 1 ≤ order) :
    |(∑ degree ∈ range order, (-1 : ℝ) ^ degree * (amount.choose degree : ℝ)) -
      (if amount = 0 then 1 else 0)| ≤ (amount.choose order : ℝ) := by
  cases order with
  | zero => omega
  | succ cutoff =>
    cases amount with
    | zero => simp [sum_range_succ']
    | succ count =>
      have alternating : (∑ degree ∈ range (cutoff + 1),
          (-1 : ℝ) ^ degree * ((count + 1).choose degree : ℝ)) =
          (-1 : ℝ) ^ cutoff * (count.choose cutoff : ℝ) := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := count) (m := cutoff))
      rw [alternating, ite_eq_right (Nat.succ_ne_zero count), sub_zero, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, Nat.choose_succ_succ, Nat.cast_add]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private theorem pointwise (primes : Finset ℕ) (hit : ℕ → Prop)
    {order : ℕ} (positive : 1 ≤ order) :
    |(∑ subset ∈ primes.powerset with subset.card < order,
        (-1 : ℝ) ^ subset.card * (if ∀ prime ∈ subset, hit prime then 1 else 0)) -
      (if ∀ prime ∈ primes, ¬hit prime then 1 else 0)| ≤
    ∑ subset ∈ primes.powersetCard order, if ∀ prime ∈ subset, hit prime then (1 : ℝ) else 0 := by
  let taken := primes.filter hit
  have lower : (primes.powerset.filter (fun subset => subset.card < order)).filter
      (fun subset => ∀ prime ∈ subset, hit prime) =
      taken.powerset.filter (fun subset => subset.card < order) := by
    ext subset
    simp only [taken, mem_filter, mem_powerset, subset_iff]
    grind
  have upper : (primes.powersetCard order).filter (fun subset => ∀ prime ∈ subset, hit prime) =
      taken.powersetCard order := by
    ext subset
    simp only [taken, mem_filter, mem_powersetCard, subset_iff]
    grind
  have no_hits : (∀ prime ∈ primes, ¬hit prime) ↔ taken.card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, lower, grouped, sum_boole, upper, card_powersetCard]
  simp only [no_hits]
  exact alternating_bound taken.card positive

theorem truncation (primes points : Finset ℕ) (hits : ℕ → ℕ → Prop)
    {order : ℕ} (positive : 1 ≤ order) :
    |(∑ subset ∈ primes.powerset with subset.card < order,
        (-1 : ℝ) ^ subset.card *
          ((points.filter fun point => ∀ prime ∈ subset, hits prime point).card : ℝ)) -
      ((points.filter fun point => ∀ prime ∈ primes, ¬hits prime point).card : ℝ)| ≤
    ∑ subset ∈ primes.powersetCard order,
      ((points.filter fun point => ∀ prime ∈ subset, hits prime point).card : ℝ) := by
  simp only [← sum_boole, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun point _ => ?_)
  exact pointwise primes (fun prime => hits prime point) positive

end Jacobsthal.Bonferroni
