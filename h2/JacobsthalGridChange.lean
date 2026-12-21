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
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

open Finset Polynomial
open scoped Classical

noncomputable section

namespace Jacobsthal.Grid

def mark (value : ℝ) : ℤ := if value < 0 then -1 else if value = 0 then 0 else 1

def unstable (poly : ℝ[X]) (step index : ℕ) : Prop :=
  ∃ value : ℝ, ((index * step : ℕ) : ℝ) ≤ value ∧ value ≤ (((index + 1) * step : ℕ) : ℝ) ∧
    mark (poly.eval ((index * step : ℕ) : ℝ)) ≠ mark (poly.eval value)

private theorem root_between (poly : ℝ[X]) {left right : ℝ} (ordered : left ≤ right)
    (different : mark (poly.eval left) ≠ mark (poly.eval right)) :
    ∃ root ∈ Set.Icc left right, poly.eval root = 0 := by
  rcases lt_trichotomy (poly.eval left) 0 with negative | zero | positive
  · have upper : 0 ≤ poly.eval right := by
      by_contra! below
      exact different (by simp only [mark, ite_eq_left negative, ite_eq_left below])
    exact intermediate_value_Icc ordered poly.continuousOn ⟨negative.le, upper⟩
  · exact ⟨left, ⟨le_rfl, ordered⟩, zero⟩
  · have lower : poly.eval right ≤ 0 := by
      by_contra! above
      exact different (by simp [mark, positive.not_gt, positive.ne', above.not_gt, above.ne'])
    exact intermediate_value_Icc' ordered poly.continuousOn ⟨lower, positive.le⟩

theorem unstable_count (poly : ℝ[X]) (step length : ℕ) (pos : 0 < step) :
    ((range length).filter (unstable poly step)).card ≤ 2 * poly.natDegree := by
  by_cases zero : poly = 0
  · simp [zero, unstable]
  let cells := (range length).filter (unstable poly step)
  have existsRoot (cell : ↥cells) :
      ∃ root ∈ Set.Icc ((cell.val * step : ℕ) : ℝ) (((cell.val + 1) * step : ℕ) : ℝ),
        poly.eval root = 0 := by
    obtain ⟨value, lower, upper, different⟩ := (mem_filter.mp cell.property).2
    obtain ⟨root, interval, vanish⟩ := root_between poly lower different
    exact ⟨root, ⟨interval.1, interval.2.trans upper⟩, vanish⟩
  choose root interval vanish using existsRoot
  let encode : ↥cells → ↥(range 2 ×ˢ poly.roots.toFinset) := fun cell ↦
    ⟨(cell.val % 2, root cell), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots zero).mpr (vanish cell))⟩⟩
  have adjacent (first second : ↥cells) (same : root first = root second) :
      first.val ≤ second.val + 1 := by
    have bound := (interval first).1.trans (same.trans_le (interval second).2)
    exact Nat.le_of_mul_le_mul_right (by exact_mod_cast bound) pos
  have injective : Function.Injective encode := by
    intro first second equal
    have parity : first.val % 2 = second.val % 2 := congrArg (fun code ↦ code.val.1) equal
    have same : root first = root second := congrArg (fun code ↦ code.val.2) equal
    have forward := adjacent first second same
    have backward := adjacent second first same.symm
    apply Subtype.ext
    omega
  refine (card_le_card_of_injective injective).trans ?_
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left 2 (poly.roots.toFinset_card_le.trans (Polynomial.card_roots' poly))

theorem changes (poly : ℝ[X]) (step length : ℕ) (pos : 0 < step) :
    ((range length).filter (fun index ↦ mark (poly.eval ((index * step : ℕ) : ℝ)) ≠
      mark (poly.eval (((index + 1) * step : ℕ) : ℝ)))).card ≤ 2 * poly.natDegree := by
  refine le_trans (card_le_card ?_) (unstable_count poly step length pos)
  intro index member
  obtain ⟨inside, different⟩ := mem_filter.mp member
  exact mem_filter.mpr ⟨inside, _, Nat.cast_le.mpr (Nat.mul_le_mul_right step (Nat.le_succ index)),
    le_rfl, different⟩

end Jacobsthal.Grid
