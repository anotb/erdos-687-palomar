-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalGridChange
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open Polynomial

namespace Jacobsthal.Grid

lemma mark_zero_iff (value : ℝ) : mark value = 0 ↔ value = 0 := by
  rcases lt_trichotomy value 0 with negative | zero | positive
  · simp [mark, negative, negative.ne]
  · simp [mark, zero]
  · simp [mark, positive.not_gt, positive.ne']

private theorem negative_mark (value : ℝ) : mark value = -1 ↔ value < 0 := by
  by_cases negative : value < 0
  · simp [mark, negative]
  rw [mark, ite_eq_right negative]
  split <;> norm_num [negative]

private theorem ordered_mark : Monotone mark := by
  intro small large order
  rcases lt_trichotomy large 0 with negative | zero | positive
  · simp [mark, negative, order.trans_lt negative]
  · subst large
    rcases order.eq_or_lt with rfl | below
    · exact le_rfl
    · norm_num [mark, below]
  · unfold mark
    rw [ite_eq_right positive.not_gt, ite_eq_right positive.ne']
    split_ifs <;> norm_num

theorem mark_inside {degree : ℕ} (poly : ℝ[X]) (low : poly.natDegree ≤ degree)
    {left right point : ℝ} (first : left ≤ point) (last : point ≤ right)
    (same : ∀ index : ℕ, index ≤ degree →
      mark (((derivative^[index]) poly).eval left) =
        mark (((derivative^[index]) poly).eval right)) :
    mark (poly.eval left) = mark (poly.eval point) := by
  induction degree generalizing poly point with
  | zero =>
    rw [eq_C_of_natDegree_le_zero low, eval_C, eval_C]
  | succ degree previous =>
    have signs (value : ℝ) (member : value ∈ Set.Icc left right) :
        mark (poly.derivative.eval left) = mark (poly.derivative.eval value) := by
      refine previous poly.derivative ((natDegree_derivative_le poly).trans (by omega))
        member.1 member.2 ?_
      intro index bound
      exact same index.succ (Nat.succ_le_succ bound)
    have ends : mark (poly.eval left) = mark (poly.eval right) := same 0 (Nat.zero_le _)
    have beginMem : left ∈ Set.Icc left right := ⟨le_rfl, first.trans last⟩
    have endMem : right ∈ Set.Icc left right := ⟨first.trans last, le_rfl⟩
    have middle : point ∈ Set.Icc left right := ⟨first, last⟩
    have below (value : ℝ) (member : value ∈ interior (Set.Icc left right)) :
        poly.derivative.eval value < 0 ↔ poly.derivative.eval left < 0 := by
      rw [← negative_mark, ← negative_mark, signs value (interior_subset member)]
    by_cases negative : poly.derivative.eval left < 0
    · have decreasing : AntitoneOn (fun value => poly.eval value) (Set.Icc left right) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc left right)
          poly.differentiable.continuous.continuousOn poly.differentiableOn ?_
        intro value member
        rw [poly.deriv]
        exact ((below value member).mpr negative).le
      exact le_antisymm (ends.le.trans (ordered_mark (decreasing middle endMem last)))
        (ordered_mark (decreasing beginMem middle first))
    · have increasing : MonotoneOn (fun value => poly.eval value) (Set.Icc left right) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc left right)
          poly.differentiable.continuous.continuousOn poly.differentiableOn ?_
        intro value member
        rw [poly.deriv]
        exact le_of_not_gt fun smaller => negative ((below value member).mp smaller)
      exact le_antisymm (ordered_mark (increasing beginMem middle first))
        ((ordered_mark (increasing middle endMem last)).trans ends.ge)

end Jacobsthal.Grid
