-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalGridMark

@[expose] public section

open Finset Polynomial
open scoped Classical Polynomial.Bivariate

noncomputable section

namespace Jacobsthal.Grid

def edge (step index : ℕ) : ℝ := ((index * step : ℕ) : ℝ)

def spanOf (step index : ℕ) : Set ℝ := Set.Icc (edge step index) (edge step (index + 1))

def row (poly : ℝ[X][Y]) (order : ℕ) (height : ℝ) : ℝ[X] :=
  (derivative^[order] poly).eval (C height)

def column (poly : ℝ[X][Y]) (left : ℝ) : ℝ[X] := poly.map (evalRingHom left)

theorem row_degree {degree : ℕ} {poly : ℝ[X][Y]}
    (bounded : ∀ power, (poly.coeff power).natDegree ≤ degree) (order : ℕ) (height : ℝ) :
    (row poly order height).natDegree ≤ degree := by
  rw [row, eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro power _
  rw [coeff_iterate_derivative, ← map_pow]
  exact (natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_smul_le _ _).trans (bounded _)) (natDegree_C _).le)).trans_eq (Nat.add_zero _)

theorem column_row (poly : ℝ[X][Y]) (order : ℕ) (left height : ℝ) :
    (derivative^[order] (column poly left)).eval height = (row poly order height).eval left := by
  rw [column, iterate_derivative_map, map_evalRingHom_eval]
  rfl

theorem edge_lt {step : ℕ} (positive : 0 < step) (index : ℕ) :
    edge step index < edge step (index + 1) := by
  exact Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self index) positive)

theorem nonempty_value {step : ℕ} (positive : 0 < step) {poly : ℝ[X][Y]} (valid : poly ≠ 0)
    (first last : ℕ) :
    ∃ left ∈ spanOf step first, ∃ height ∈ spanOf step last, poly.evalEval left height ≠ 0 := by
  by_contra! vanishes
  have zero (left : ℝ) (member : left ∈ spanOf step first) : column poly left = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.Icc_infinite (edge_lt positive last)).mono ?_)
    intro height inside
    change (poly.map (evalRingHom left)).eval height = 0
    rw [map_evalRingHom_eval]
    exact vanishes left member height inside
  apply valid
  apply Polynomial.ext
  intro power
  rw [coeff_zero]
  refine eq_zero_of_infinite_isRoot _ ((Set.Icc_infinite (edge_lt positive first)).mono ?_)
  intro left member
  have equality := congrArg (fun item : ℝ[X] => item.coeff power) (zero left member)
  change (poly.coeff power).eval left = 0
  simpa only [column, coeff_map, coe_evalRingHom, coeff_zero] using equality

theorem cell_edge {step degree first last : ℕ} (positive : 0 < step) {poly : ℝ[X][Y]}
    (valid : poly ≠ 0) (bound : poly.natDegree ≤ degree)
    {left height : ℝ} (across : left ∈ spanOf step first) (up : height ∈ spanOf step last)
    (hit : poly.evalEval left height = 0) :
    ∃ order ≤ degree, unstable (row poly order (edge step last)) step first ∨
      unstable (row poly order (edge step (last + 1))) step first ∨
      unstable (derivative^[order] (column poly (edge step first))) step last := by
  by_contra! stable
  have constant (horizontal : ℝ) (inside : horizontal ∈ spanOf step first)
      (vertical : ℝ) (within : vertical ∈ spanOf step last) :
      mark (poly.evalEval (edge step first) (edge step last)) =
        mark (poly.evalEval horizontal vertical) := by
    have base : mark (poly.evalEval (edge step first) (edge step last)) =
        mark (poly.evalEval horizontal (edge step last)) := by
      exact not_ne_iff.mp (fun different =>
        (stable 0 (Nat.zero_le _)).1 ⟨horizontal, inside.1, inside.2, different⟩)
    refine base.trans ?_
    rw [← map_evalRingHom_eval, ← map_evalRingHom_eval]
    refine mark_inside (column poly horizontal) (natDegree_map_le.trans bound) within.1 within.2 ?_
    intro order small
    obtain ⟨bottom, top, side⟩ := stable order small
    have low := not_ne_iff.mp (show ¬ (mark ((row poly order (edge step last)).eval (edge step first)) ≠
        mark ((row poly order (edge step last)).eval horizontal)) from
      fun different => bottom ⟨horizontal, inside.1, inside.2, different⟩)
    have high := not_ne_iff.mp (show ¬ (mark ((row poly order (edge step (last + 1))).eval
        (edge step first)) ≠ mark ((row poly order (edge step (last + 1))).eval horizontal)) from
      fun different => top ⟨horizontal, inside.1, inside.2, different⟩)
    rw [column_row, column_row, ← low, ← high, ← column_row, ← column_row]
    exact not_ne_iff.mp fun different => side ⟨_, (edge_lt positive last).le, le_rfl, different⟩
  obtain ⟨horizontal, inside, vertical, within, nonzero⟩ := nonempty_value positive valid first last
  exact nonzero ((mark_zero_iff _).mp ((constant horizontal inside vertical within).symm.trans
    ((constant left across height up).trans ((mark_zero_iff _).mpr hit))))

end Jacobsthal.Grid
