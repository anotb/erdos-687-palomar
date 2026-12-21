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
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open Real Finset

namespace Jacobsthal.Signed.Boundary.Linear

private theorem log_product_sum (limit : ℕ) :
    log (∏ prime ∈ Nat.primesLE limit, (1 - (prime : ℝ)⁻¹)) =
      ∑ prime ∈ Nat.primesLE limit, log (1 - (prime : ℝ)⁻¹) := by
  refine Real.log_prod ?_
  intro prime member
  have high : 1 < (prime : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp member).2.one_lt
  exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ high)).ne'

private theorem log_term {value : ℝ} (high : 1 < value) :
    |log (1 - value⁻¹) + 1 / value| ≤ 1 / (value - 1) - 1 / value := by
  have pos := zero_lt_one.trans high
  have inside := sub_pos.mpr (inv_lt_one_of_one_lt₀ high)
  have upper := log_le_sub_one_of_pos inside
  have lower := one_sub_inv_le_log_of_pos inside
  have inverse : (1 - value⁻¹)⁻¹ = 1 + 1 / (value - 1) := by
    have factor : 1 - value⁻¹ = (value - 1) / value := by
      rw [sub_div, div_self pos.ne', one_div]
    rw [factor, inv_div]
    calc
      _ = (value - 1 + 1) / (value - 1) := by rw [sub_add_cancel]
      _ = _ := by rw [add_div, div_self (sub_pos.mpr high).ne']
  rw [inverse] at lower
  have sign : log (1 - value⁻¹) + 1 / value ≤ 0 := by
    rw [one_div]
    linarith only [upper]
  rw [abs_of_nonpos sign]
  linarith only [lower]

private theorem reciprocal_difference {first last : ℕ} (order : first ≤ last) :
    (∑ value ∈ Ioc first last, (1 / ((value : ℝ) - 1) - 1 / (value : ℝ))) =
      1 / (first : ℝ) - 1 / (last : ℝ) := by
  induction last, order using Nat.le_induction with
  | base => simp
  | succ last order prior =>
    rw [sum_Ioc_succ_top order, prior, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring

theorem log_interval {left right : ℝ} (low : 2 ≤ left) (order : left ≤ right) :
    |Real.log (∏ prime ∈ Nat.primesLE ⌊right⌋₊, (1 - (prime : ℝ)⁻¹)) -
      Real.log (∏ prime ∈ Nat.primesLE ⌊left⌋₊, (1 - (prime : ℝ)⁻¹)) +
      (∑ prime ∈ Finset.Ioc ⌊left⌋₊ ⌊right⌋₊ with Nat.Prime prime, 1 / (prime : ℝ))| ≤
      2 / left := by
  have ordered := Nat.floor_mono order
  have interval : Nat.primesLE ⌊right⌋₊ \ Nat.primesLE ⌊left⌋₊ =
      (Ioc ⌊left⌋₊ ⌊right⌋₊).filter Nat.Prime := by
    ext prime
    simp only [mem_sdiff, Nat.mem_primesLE, mem_filter, mem_Ioc]
    grind
  have floorLow : 1 ≤ (⌊left⌋₊ : ℝ) := by linarith only [low, Nat.lt_floor_add_one left]
  rw [log_product_sum, log_product_sum, ← sum_sdiff_eq_sub (Nat.primesLE_mono ordered),
    interval, ← sum_add_distrib]
  calc
    _ ≤ ∑ value ∈ Ioc ⌊left⌋₊ ⌊right⌋₊, |log (1 - (value : ℝ)⁻¹) + 1 / (value : ℝ)| :=
      (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))
    _ ≤ ∑ value ∈ Ioc ⌊left⌋₊ ⌊right⌋₊, (1 / ((value : ℝ) - 1) - 1 / (value : ℝ)) :=
      sum_le_sum fun _ member => log_term (floorLow.trans_lt (Nat.cast_lt.mpr (mem_Ioc.mp member).1))
    _ = 1 / (⌊left⌋₊ : ℝ) - 1 / (⌊right⌋₊ : ℝ) := reciprocal_difference ordered
    _ ≤ 1 / (⌊left⌋₊ : ℝ) := sub_le_self _ (by positivity)
    _ ≤ 2 / left := by
      rw [div_le_div_iff₀ (zero_lt_one.trans_le floorLow) (by linarith only [low])]
      linarith only [floorLow, Nat.lt_floor_add_one left]

end Jacobsthal.Signed.Boundary.Linear
