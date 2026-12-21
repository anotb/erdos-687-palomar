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
public import Conjectures.Erdos.EpsMrtMajorArc.P008

@[expose] public section

open Finset Real Erdos970.Mertens

noncomputable section

namespace Jacobsthal.Mertens

def constant : ℝ := log 4 + 6 + E₁

def allowance (bottom : ℝ) : ℝ := (8 * constant + 4) / bottom

def through (bound : ℝ) : Finset ℕ := (Ioc 0 ⌊exp bound⌋₊).filter Nat.Prime

theorem constant_nonneg : 0 ≤ constant := by
  unfold constant
  linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num), E₁.nonneg]

theorem through_mem {bound : ℝ} {prime : ℕ} :
    prime ∈ through bound ↔ prime.Prime ∧ log prime ≤ bound := by
  rw [through, mem_filter, mem_Ioc, and_comm]
  refine and_congr_right fun isPrime => ?_
  rw [and_iff_right isPrime.pos, Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (by exact_mod_cast isPrime.pos)]

theorem cumulative {bound : ℝ} (large : 1 ≤ bound) :
    |(∑ prime ∈ through bound, (1 : ℝ) / prime) - log bound - M| ≤ constant / bound := by
  have enough : 2 ≤ exp bound := by linarith [add_one_le_exp bound]
  have estimate := E₂p.abs_le enough
  unfold E₂p at estimate
  rw [log_exp] at estimate
  exact estimate

theorem primes_in_slab {bottom lower upper : ℝ} {primes : Finset ℕ}
    (big : 16 ≤ bottom) (start : bottom / 2 ≤ lower) (ordered : lower ≤ upper)
    (support : ∀ prime ∈ primes, prime.Prime ∧ lower ≤ log prime ∧ log prime ≤ upper) :
    ∑ prime ∈ primes, (1 : ℝ) / prime ≤ log upper - log lower + allowance bottom := by
  have separate : Disjoint (through (lower - 1)) primes := by
    refine disjoint_left.mpr fun prime early inside => ?_
    linarith [(through_mem.mp early).2, (support prime inside).2.1]
  have contained : through (lower - 1) ∪ primes ⊆ through upper := by
    intro prime member
    rcases mem_union.mp member with early | inside
    · obtain ⟨isPrime, before⟩ := through_mem.mp early
      exact through_mem.mpr ⟨isPrime, by linarith⟩
    · exact through_mem.mpr ⟨(support prime inside).1, (support prime inside).2.2⟩
  have compare := sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ => (1 : ℝ) / prime)
    contained (fun _ _ _ => by positivity)
  rw [sum_union separate] at compare
  have high := (abs_le.mp (cumulative (bound := upper) (by linarith))).2
  have low := (abs_le.mp (cumulative (bound := lower - 1) (by linarith))).1
  have small : 0 < lower - 1 := by linarith
  have pos : 0 < lower := by linarith
  have step := log_le_sub_one_of_pos (div_pos pos small)
  rw [log_div pos.ne' small.ne', show lower / (lower - 1) - 1 = 1 / (lower - 1) by
    field_simp; ring] at step
  have relax (amount point : ℝ) (nonneg : 0 ≤ amount) (far : bottom / 4 ≤ point) :
      amount / point ≤ 4 * amount / bottom := by
    rw [div_le_div_iff₀ (by linarith : 0 < point) (by linarith : 0 < bottom)]
    linarith only [mul_le_mul_of_nonneg_left far nonneg]
  have total : constant / upper + constant / (lower - 1) + 1 / (lower - 1) ≤ allowance bottom := by
    refine (add_le_add (add_le_add (relax constant upper constant_nonneg (by linarith))
      (relax constant (lower - 1) constant_nonneg (by linarith)))
      (relax 1 (lower - 1) (by norm_num) (by linarith))).trans_eq ?_
    unfold allowance
    ring
  linarith only [compare, high, low, step, total]

end Jacobsthal.Mertens
