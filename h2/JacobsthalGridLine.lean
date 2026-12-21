-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalTranslate

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate

namespace Jacobsthal.Grid

private theorem restrict_eval (poly : ℝ[X][Y]) (graph : ℝ[X]) (point : ℝ) :
    (poly.eval graph).eval point = poly.evalEval point (graph.eval point) := by
  rw [← map_evalRingHom_eval]
  change evalRingHom point (poly.eval graph) =
    (poly.map (evalRingHom point)).eval (evalRingHom point graph)
  rw [eval_map_apply]

theorem invariant_line {poly : ℝ[X][Y]} (irreducible : Irreducible poly)
    {shift : ℤ × ℤ} (horizontal : shift.1 ≠ 0) (divides : poly ∣ translate poly shift)
    {left height : ℝ} (hit : poly.evalEval left height = 0) :
    ∃ slope offset : ℝ, ∀ first second : ℝ, poly.evalEval first second = 0 →
      second = slope * first + offset := by
  have nonzero : (shift.1 : ℝ) ≠ 0 := by exact_mod_cast horizontal
  let slope := (shift.2 : ℝ) / shift.1
  let offset := height - slope * left
  let graph : ℝ[X] := C slope * X + C offset
  let location := fun index : ℕ ↦ left + (index : ℝ) * shift.1
  have graph_eval (point : ℝ) : graph.eval point = slope * point + offset := by
    simp only [graph, eval_add, eval_mul, eval_C, eval_X]
  have increment (point : ℝ) : graph.eval (point + shift.1) = graph.eval point + shift.2 := by
    have scale : slope * shift.1 = (shift.2 : ℝ) := div_mul_cancel₀ _ nonzero
    rw [graph_eval, graph_eval, mul_add, scale]
    ring
  have orbit (index : ℕ) : poly.evalEval (location index) (graph.eval (location index)) = 0 := by
    induction index with
    | zero =>
      have start : graph.eval left = height := by rw [graph_eval]; unfold offset; ring
      rw [show location 0 = left by simp [location], start]
      exact hit
    | succ index previous =>
      have moved := evalEval_dvd (location index) (graph.eval (location index)) divides
      rw [previous, zero_dvd_iff, translate_eval] at moved
      have nextPoint : location (index + 1) = location index + shift.1 := by
        unfold location
        push_cast
        ring
      rw [nextPoint, increment]
      exact moved
  have injective : Function.Injective location := by
    intro first second equal
    unfold location at equal
    exact_mod_cast mul_right_cancel₀ nonzero (add_left_cancel equal)
  have vanishes : poly.eval graph = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective injective).mono ?_
    rintro _ ⟨index, rfl⟩
    change (poly.eval graph).eval (location index) = 0
    rw [restrict_eval, orbit]
  have factor : X - C graph ∣ poly := dvd_iff_isRoot.mpr vanishes
  have reverse := ((irreducible_X_sub_C graph).associated_of_dvd irreducible factor).symm.dvd
  refine ⟨slope, offset, fun first second zero ↦ ?_⟩
  have onLine := evalEval_dvd first second reverse
  rw [zero, zero_dvd_iff, evalEval_sub, evalEval_X, evalEval_C, graph_eval, sub_eq_zero] at onLine
  exact onLine

end Jacobsthal.Grid
