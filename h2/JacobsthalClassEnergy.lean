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

@[expose] public section

open Finset

noncomputable section

namespace Jacobsthal.Spectrum

def classSum (points : Finset ℕ) (coord : ℕ → ℕ) (weight : ℕ → ℝ) (label : ℕ) :=
  ∑ point ∈ points with coord point = label, weight point

def centered (points : Finset ℕ) (coord : ℕ → ℕ) (weight : ℕ → ℝ) (prime label : ℕ) :=
  classSum points coord weight label - (∑ point ∈ points, weight point) / prime

def collision (points : Finset ℕ) (coord : ℕ → ℕ) (weight : ℕ → ℝ) :=
  ∑ left ∈ points, ∑ right ∈ points,
    if coord left = coord right then weight left * weight right else 0

variable {points : Finset ℕ} {coord : ℕ → ℕ} {prime : ℕ}

theorem class_energy (weight : ℕ → ℝ) (inside : ∀ point ∈ points, coord point < prime) :
    (∑ label ∈ range prime, classSum points coord weight label ^ 2) =
      collision points coord weight := by
  have lands : ∀ point ∈ points, coord point ∈ range prime :=
    fun point member => mem_range.mpr (inside point member)
  calc
    _ = ∑ point ∈ points, weight point * classSum points coord weight (coord point) := by
      rw [← sum_fiberwise_of_maps_to lands]
      refine sum_congr rfl fun label _ => ?_
      rw [sq, classSum, sum_mul]
      refine sum_congr rfl fun point member => ?_
      rw [(mem_filter.mp member).2, classSum]
    _ = _ := by
      unfold collision
      refine sum_congr rfl fun left _ => ?_
      rw [classSum, mul_sum, sum_filter]
      exact sum_congr rfl fun right _ => by
        by_cases equal : coord left = coord right
        · simp only [equal, ite_true]
        simp only [ite_eq_right equal, ite_eq_right (Ne.symm equal)]

theorem variance (weight : ℕ → ℝ) (pos : 0 < prime)
    (inside : ∀ point ∈ points, coord point < prime) :
    (prime : ℝ) * (∑ label ∈ range prime, centered points coord weight prime label ^ 2) =
      prime * collision points coord weight - (∑ point ∈ points, weight point) ^ 2 := by
  have total : (∑ label ∈ range prime, classSum points coord weight label) =
      ∑ point ∈ points, weight point :=
    sum_fiberwise_of_maps_to (fun point member => mem_range.mpr (inside point member)) weight
  have nonzero : (prime : ℝ) ≠ 0 := (Nat.cast_pos.mpr pos).ne'
  simp only [centered, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    total, class_energy weight inside, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

theorem variance_congr (weight : ℕ → ℝ) (pos : 0 < prime) {other : ℕ → ℕ}
    (inside : ∀ point ∈ points, coord point < prime)
    (within : ∀ point ∈ points, other point < prime)
    (same : ∀ left ∈ points, ∀ right ∈ points, coord left = coord right ↔ other left = other right) :
    (prime : ℝ) * (∑ label ∈ range prime, centered points coord weight prime label ^ 2) =
      prime * ∑ label ∈ range prime, centered points other weight prime label ^ 2 := by
  rw [variance weight pos inside, variance weight pos within]
  have equal : collision points coord weight = collision points other weight := by
    refine sum_congr rfl fun left first => sum_congr rfl fun right second => ?_
    simp only [same left first right second]
  rw [equal]

end Jacobsthal.Spectrum
