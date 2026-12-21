-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalGridCell
public import JacobsthalGridPairs

@[expose] public section

open Finset Polynomial
open scoped Classical Polynomial.Bivariate

noncomputable section

namespace Jacobsthal.Grid

def touched (step length : ℕ) (family : ℕ → ℝ[X]) (put : ℕ → ℕ → ℕ × ℕ) :=
  (range length).biUnion fun index =>
    ((range length).filter (unstable (family index) step)).image (put index)

theorem touched_bound {step length degree : ℕ} (positive : 0 < step)
    {family : ℕ → ℝ[X]} (put : ℕ → ℕ → ℕ × ℕ) (bound : ∀ index, (family index).natDegree ≤ degree) :
    (touched step length family put).card ≤ length * (2 * degree) := by
  unfold touched
  refine le_trans (card_biUnion_le_card_mul _ _ (2 * degree) ?_) (by rw [card_range])
  exact fun index _ => card_image_le.trans
    ((unstable_count _ _ _ positive).trans (Nat.mul_le_mul_left 2 (bound index)))

theorem touches {step length rowIndex position : ℕ} {family : ℕ → ℝ[X]}
    (put : ℕ → ℕ → ℕ × ℕ) (first : rowIndex < length) (last : position < length)
    (bad : unstable (family rowIndex) step position) :
    put rowIndex position ∈ touched step length family put :=
  mem_biUnion.mpr ⟨rowIndex, mem_range.mpr first, mem_image_of_mem _
    (mem_filter.mpr ⟨mem_range.mpr last, bad⟩)⟩

def across (height position : ℕ) := (position, height)

def marked (poly : ℝ[X][Y]) (step length order : ℕ) :=
  touched step length (fun index => row poly order (edge step index)) across ∪
  touched step length (fun index => row poly order (edge step (index + 1))) across ∪
  touched step length (fun index => derivative^[order] (column poly (edge step index))) Prod.mk

theorem marked_bound {step length degree : ℕ} (positive : 0 < step) {poly : ℝ[X][Y]}
    (outer : poly.natDegree ≤ degree) (inner : ∀ power, (poly.coeff power).natDegree ≤ degree)
    (order : ℕ) : (marked poly step length order).card ≤ 3 * (length * (2 * degree)) := by
  unfold marked
  have size := row_degree inner order
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) le_rfl).trans ?_)
  rw [show 3 * (length * (2 * degree)) =
    length * (2 * degree) + length * (2 * degree) + length * (2 * degree) by ring]
  refine Nat.add_le_add (Nat.add_le_add (touched_bound positive _ (fun _ => size _))
    (touched_bound positive _ (fun _ => size _))) (touched_bound positive _ ?_)
  intro index
  exact (natDegree_iterate_derivative _ _).trans
    ((Nat.sub_le _ _).trans (natDegree_map_le.trans outer))

theorem inside_cell {step : ℕ} (positive : 0 < step) (value : ℕ) :
    (value : ℝ) ∈ spanOf step (value / step) := by
  refine ⟨Nat.cast_le.mpr (Nat.div_mul_le_self value step), Nat.cast_le.mpr ?_⟩
  exact ((Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)).le

theorem grid_cover {step length degree : ℕ} (positive : 0 < step) {poly : ℝ[X][Y]}
    (valid : poly ≠ 0) (outer : poly.natDegree ≤ degree)
    (inner : ∀ power, (poly.coeff power).natDegree ≤ degree)
    (points : Finset (ℕ × ℕ))
    (bounded : ∀ point ∈ points, point.1 < length * step ∧ point.2 < length * step)
    (onCurve : ∀ point ∈ points, poly.evalEval (point.1 : ℝ) (point.2 : ℝ) = 0) :
    (points.image (cellOf step)).card ≤ (degree + 1) * (3 * (length * (2 * degree))) := by
  let cover := (range (degree + 1)).biUnion (marked poly step length)
  have small : cover.card ≤ (degree + 1) * (3 * (length * (2 * degree))) := by
    simpa only [card_range] using
      card_biUnion_le_card_mul (range (degree + 1)) (marked poly step length)
      (3 * (length * (2 * degree))) (fun order _ => marked_bound positive outer inner order)
  refine (card_le_card ?_).trans small
  intro cell member
  obtain ⟨point, inside, rfl⟩ := mem_image.mp member
  have first := (Nat.div_lt_iff_lt_mul positive).mpr (bounded point inside).1
  have last := (Nat.div_lt_iff_lt_mul positive).mpr (bounded point inside).2
  obtain ⟨order, low, bad⟩ := cell_edge positive valid outer
    (inside_cell positive point.1) (inside_cell positive point.2) (onCurve point inside)
  refine mem_biUnion.mpr ⟨order, mem_range.mpr (Nat.lt_succ_of_le low), ?_⟩
  rw [marked, mem_union, mem_union]
  rcases bad with bottom | top | side
  · exact Or.inl (Or.inl (touches across last first bottom))
  · exact Or.inl (Or.inr (touches across last first top))
  exact Or.inr (touches Prod.mk first last side)

theorem grid_points {step length degree budget : ℕ} (positive : 0 < step) {poly : ℝ[X][Y]}
    (valid : poly ≠ 0) (outer : poly.natDegree ≤ degree)
    (inner : ∀ power, (poly.coeff power).natDegree ≤ degree)
    (points : Finset (ℕ × ℕ))
    (bounded : ∀ point ∈ points, point.1 < length * step ∧ point.2 < length * step)
    (onCurve : ∀ point ∈ points, poly.evalEval (point.1 : ℝ) (point.2 : ℝ) = 0)
    (pairs : ∀ shift : ℤ × ℤ, shift ≠ 0 →
      ((points ×ˢ points).filter fun pair => diff pair.1 pair.2 = shift).card ≤ budget) :
    points.card ≤ (degree + 1) * (3 * (length * (2 * degree))) + (2 * step + 1) ^ 2 * budget :=
  (grid_pairs points step budget positive pairs).trans
    (Nat.add_le_add_right (grid_cover positive valid outer inner points bounded onCurve) _)

end Jacobsthal.Grid
