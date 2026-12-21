-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalGridCover
public import JacobsthalGridLine
public import JacobsthalSylvesterDegree
public import JacobsthalSylvesterNonzero

@[expose] public section

open Finset Polynomial
open scoped Classical Polynomial.Bivariate

noncomputable section

namespace Jacobsthal.Grid

abbrev Point := ℕ × ℕ

def onGraph (line : ℝ × ℝ) (point : Point) :=
  (point.2 : ℝ) = line.1 * point.1 + line.2

def onZero (poly : ℝ[X][Y]) (point : Point) :=
  poly.evalEval (point.1 : ℝ) (point.2 : ℝ) = 0

def errorBudget (degree step length : ℕ) :=
  (degree + 1) * (3 * (length * (2 * degree))) + (2 * step + 1) ^ 2 * (2 * degree ^ 2) + degree

private theorem common_root {first second : ℝ[X][Y]} {left height : ℝ}
    (positive : 0 < first.natDegree) (hit : first.evalEval left height = 0)
    (other : second.evalEval left height = 0) :
    (resultant first second).eval left = 0 := by
  obtain ⟨leftPoly, rightPoly, _, _, identity⟩ :=
    exists_mul_add_mul_eq_C_resultant first second le_rfl le_rfl (Or.inl positive.ne')
  have value := congrArg (evalEval left height) identity
  rw [evalEval_add, evalEval_mul, evalEval_mul, hit, other, zero_mul, zero_mul,
    add_zero, evalEval_C] at value
  exact value.symm

private theorem count_roots {Index : Type} (items : Finset Index) (readout : Index → ℕ)
    (unique : Set.InjOn readout items) {poly : ℝ[X]} (valid : poly ≠ 0)
    (hit : ∀ item ∈ items, poly.eval (readout item : ℝ) = 0) : items.card ≤ poly.natDegree := by
  refine le_trans ?_ (poly.roots.toFinset_card_le.trans (Polynomial.card_roots' poly))
  apply card_le_card_of_injOn (fun item => (readout item : ℝ))
  · exact fun item member => Multiset.mem_toFinset.mpr ((mem_roots valid).mpr (hit item member))
  exact fun _ first _ second equal => unique first second (Nat.cast_injective (R := ℝ) equal)

theorem shift_pairs {poly : ℝ[X][Y]} {degree : ℕ} (irreducible : Irreducible poly)
    (positive : 0 < poly.natDegree) (outer : poly.natDegree ≤ degree)
    (inner : ∀ power, (poly.coeff power).natDegree ≤ degree)
    (points : Finset Point) (unique : Set.InjOn (fun point : Point => point.1) ↑points)
    (hit : ∀ point ∈ points, onZero poly point)
    (nonlinear : ¬ ∃ line : ℝ × ℝ, ∀ point ∈ points, onGraph line point)
    (shift : ℤ × ℤ) (nonzero : shift ≠ 0) :
    ((points ×ˢ points).filter fun pair => diff pair.1 pair.2 = shift).card ≤ 2 * degree ^ 2 := by
  let pairs := (points ×ˢ points).filter fun pair => diff pair.1 pair.2 = shift
  rcases pairs.eq_empty_or_nonempty with empty | ⟨pair, member⟩
  · change pairs.card ≤ _
    rw [empty, card_empty]
    exact Nat.zero_le _
  obtain ⟨within, moved⟩ := mem_filter.mp member
  obtain ⟨first, second⟩ := mem_product.mp within
  have horizontal : shift.1 ≠ 0 := by
    intro zero
    have eq : (pair.2.1 : ℤ) - pair.1.1 = 0 := (congrArg Prod.fst moved).trans zero
    have same := unique first second (show pair.1.1 = pair.2.1 by omega)
    apply nonzero
    rw [← moved, same]
    simp [diff]
  have apart : ¬ poly ∣ translate poly shift := by
    intro divides
    obtain ⟨slope, offset, line⟩ := invariant_line irreducible horizontal divides (hit _ first)
    exact nonlinear ⟨(slope, offset), fun _ present => line _ _ (hit _ present)⟩
  have valid := resultant_nonzero irreducible positive apart
  refine le_trans (count_roots pairs (fun item => item.1.1) ?_ valid ?_)
    (resultant_degree outer ((translate_outer _ _).trans outer) inner (translate_inner inner shift))
  · intro left present right listed equal
    obtain ⟨one, same⟩ := mem_filter.mp present
    obtain ⟨two, next⟩ := mem_filter.mp listed
    have source := unique (mem_product.mp one).1 (mem_product.mp two).1 equal
    refine Prod.ext source (unique (mem_product.mp one).2 (mem_product.mp two).2 ?_)
    have delta : (left.2.1 : ℤ) - left.1.1 = (right.2.1 : ℤ) - right.1.1 :=
      congrArg Prod.fst (same.trans next.symm)
    rw [source] at delta
    change left.2.1 = right.2.1
    omega
  intro item present
  obtain ⟨inSet, same⟩ := mem_filter.mp present
  obtain ⟨base, target⟩ := mem_product.mp inSet
  refine common_root positive (hit _ base) ?_
  rw [translate_eval, ← same, diff]
  push_cast
  rw [add_sub_cancel, add_sub_cancel]
  exact hit _ target

theorem component {poly : ℝ[X][Y]} {degree length step : ℕ} (positive : 0 < step)
    (irreducible : Irreducible poly) (outer : poly.natDegree ≤ degree)
    (inner : ∀ power, (poly.coeff power).natDegree ≤ degree)
    (points : Finset Point) (unique : Set.InjOn (fun point : Point => point.1) ↑points)
    (bounded : ∀ point ∈ points, point.1 < length * step ∧ point.2 < length * step)
    (hit : ∀ point ∈ points, onZero poly point) :
    (∃ line : ℝ × ℝ, ∀ point ∈ points, onGraph line point) ∨
      points.card ≤ errorBudget degree step length := by
  by_cases linear : ∃ line : ℝ × ℝ, ∀ point ∈ points, onGraph line point
  · exact Or.inl linear
  right
  rcases Nat.eq_zero_or_pos poly.natDegree with zero | high
  · have constant := eq_C_of_natDegree_le_zero zero.le
    have valid : poly.coeff 0 ≠ 0 := by
      intro vanish
      exact irreducible.ne_zero (constant.trans (by rw [vanish, map_zero]))
    refine le_trans (count_roots points Prod.fst unique valid ?_) ((inner 0).trans (Nat.le_add_left _ _))
    intro point member
    have vanishes := hit point member
    rw [onZero, constant, evalEval_C] at vanishes
    exact vanishes
  exact (grid_points positive irreducible.ne_zero outer inner points bounded hit
    (shift_pairs irreducible high outer inner points unique hit linear)).trans (Nat.le_add_right _ _)

end Jacobsthal.Grid
