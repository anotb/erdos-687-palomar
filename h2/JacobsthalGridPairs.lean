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

@[expose] public section

open Finset

namespace Jacobsthal.Grid

def cellOf (step : ℕ) (point : ℕ × ℕ) := (point.1 / step, point.2 / step)

def diff (left right : ℕ × ℕ) : ℤ × ℤ :=
  ((right.1 : ℤ) - left.1, (right.2 : ℤ) - left.2)

private theorem nearby {step left right : ℕ} (positive : 0 < step)
    (same : left / step = right / step) :
    (right : ℤ) - left ∈ Icc (-(step : ℤ)) (step : ℤ) := by
  have first := Nat.mod_add_div left step
  have second := Nat.mod_add_div right step
  rw [same] at first
  have low := Nat.mod_lt left positive
  have high := Nat.mod_lt right positive
  rw [mem_Icc]
  omega

private theorem diff_ne_zero {left right : ℕ × ℕ} (different : left ≠ right) :
    diff left right ≠ 0 := by
  intro equal
  have first : (right.1 : ℤ) - left.1 = 0 := congrArg Prod.fst equal
  have second : (right.2 : ℤ) - left.2 = 0 := congrArg Prod.snd equal
  exact different (Prod.ext (by omega) (by omega))

theorem grid_pairs (points : Finset (ℕ × ℕ)) (step budget : ℕ) (positive : 0 < step)
    (bound : ∀ shift : ℤ × ℤ, shift ≠ 0 →
      ((points ×ˢ points).filter fun pair ↦ diff pair.1 pair.2 = shift).card ≤ budget) :
    points.card ≤ (points.image (cellOf step)).card + (2 * step + 1) ^ 2 * budget := by
  let window := Icc (-(step : ℤ)) (step : ℤ)
  let shifts := (window ×ˢ window).erase (0 : ℤ × ℤ)
  let pairs := fun shift : ℤ × ℤ ↦ (points ×ˢ points).filter fun pair ↦ diff pair.1 pair.2 = shift
  let crowded := (shifts.biUnion pairs).image Prod.fst
  have windowSize : window.card = 2 * step + 1 := by
    unfold window
    rw [Int.card_Icc]
    omega
  have shiftCount : shifts.card ≤ (2 * step + 1) ^ 2 := by
    refine (card_le_card (erase_subset _ _)).trans_eq ?_
    rw [card_product, windowSize, sq]
  have crowdedCount : crowded.card ≤ (2 * step + 1) ^ 2 * budget := by
    calc
      _ ≤ (shifts.biUnion pairs).card := card_image_le
      _ ≤ ∑ shift ∈ shifts, (pairs shift).card := card_biUnion_le
      _ ≤ ∑ _shift ∈ shifts, budget :=
        sum_le_sum fun shift member ↦ bound shift (mem_erase.mp member).1
      _ = shifts.card * budget := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right budget shiftCount
  have isolated : (points \ crowded).card ≤ (points.image (cellOf step)).card := by
    refine card_le_card_of_injOn (cellOf step)
      (fun _ member ↦ mem_image_of_mem _ (mem_sdiff.mp member).1) ?_
    intro left leftMem right rightMem same
    by_contra different
    have shiftIn : diff left right ∈ shifts :=
      mem_erase.mpr ⟨diff_ne_zero different, mem_product.mpr
        ⟨nearby positive (congrArg Prod.fst same), nearby positive (congrArg Prod.snd same)⟩⟩
    have pairIn : (left, right) ∈ pairs (diff left right) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp leftMem).1, (mem_sdiff.mp rightMem).1⟩, rfl⟩
    exact (mem_sdiff.mp leftMem).2
      (mem_image.mpr ⟨(left, right), mem_biUnion.mpr ⟨_, shiftIn, pairIn⟩, rfl⟩)
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add isolated crowdedCount)

end Jacobsthal.Grid
