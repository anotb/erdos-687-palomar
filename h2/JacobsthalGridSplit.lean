-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalGridFactors

@[expose] public section

open Polynomial Finset
open scoped Classical Polynomial.Bivariate

namespace Jacobsthal.Grid

private theorem swap_nonzero {poly : ℝ[X][Y]} (valid : poly ≠ 0) : Bivariate.swap poly ≠ 0 := by
  intro vanish
  apply valid
  apply (Bivariate.swap (R := ℝ)).injective
  rw [vanish, _root_.map_zero]

private theorem irreducible_degree_pos {part : ℝ[X][Y]} (irred : Irreducible part) :
    0 < part.natDegree + (Bivariate.swap part).natDegree := by
  by_contra! small
  have outer : part.natDegree ≤ 0 := by omega
  have inner : (Bivariate.swap part).natDegree ≤ 0 := by omega
  have constant : part = C (C ((part.coeff 0).coeff 0)) :=
    (eq_C_of_natDegree_le_zero outer).trans
      (congrArg C (eq_C_of_natDegree_le_zero (inner_iff.mpr inner 0)))
  have nonzero : (part.coeff 0).coeff 0 ≠ 0 := by
    intro vanish
    apply irred.ne_zero
    rw [constant, vanish, _root_.map_zero, _root_.map_zero]
  apply irred.not_isUnit
  rw [constant]
  exact ((isUnit_iff_ne_zero.mpr nonzero).map (C : ℝ →+* ℝ[X])).map (C : ℝ[X] →+* ℝ[X][Y])

private theorem divisor_pieces (poly : ℝ[X][Y]) : poly ≠ 0 →
    ∃ parts : Finset ℝ[X][Y], parts.card ≤ poly.natDegree + (Bivariate.swap poly).natDegree ∧
      (∀ part ∈ parts, Irreducible part ∧ part ∣ poly) ∧
      ∀ left height : ℝ, poly.evalEval left height = 0 →
        ∃ part ∈ parts, part.evalEval left height = 0 := by
  induction poly using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun valid => (valid rfl).elim
  | unit poly unit =>
    intro _
    refine ⟨∅, by simp, by simp, ?_⟩
    intro left height vanish
    exact ((unit.map (evalEvalRingHom left height)).ne_zero vanish).elim
  | mul rest factor valid irred inductionHyp =>
    intro _
    obtain ⟨parts, small, divisors, zeros⟩ := inductionHyp valid
    refine ⟨insert factor parts, ?_, ?_, ?_⟩
    · refine (card_insert_le factor parts).trans ?_
      have positive := irreducible_degree_pos irred
      rw [natDegree_mul irred.ne_zero valid, _root_.map_mul,
        natDegree_mul (swap_nonzero irred.ne_zero) (swap_nonzero valid)]
      omega
    · intro part member
      rcases mem_insert.mp member with rfl | old
      · exact ⟨irred, dvd_mul_right _ _⟩
      · obtain ⟨irreducible, divides⟩ := divisors part old
        exact ⟨irreducible, dvd_mul_of_dvd_right divides _⟩
    · intro left height vanish
      rw [evalEval_mul, mul_eq_zero] at vanish
      rcases vanish with root | root
      · exact ⟨factor, mem_insert_self _ _, root⟩
      · obtain ⟨part, member, found⟩ := zeros left height root
        exact ⟨part, mem_insert_of_mem member, found⟩

theorem pieces {poly : ℝ[X][Y]} {degree : ℕ} (valid : poly ≠ 0)
    (outer : poly.natDegree ≤ degree) (inner : ∀ power, (poly.coeff power).natDegree ≤ degree) :
    ∃ parts : Finset ℝ[X][Y], parts.card ≤ 2 * degree ∧
      (∀ part ∈ parts, Irreducible part ∧ part.natDegree ≤ degree ∧
        ∀ power, (part.coeff power).natDegree ≤ degree) ∧
      ∀ left height : ℝ, poly.evalEval left height = 0 →
        ∃ part ∈ parts, part.evalEval left height = 0 := by
  obtain ⟨parts, small, divisors, zeros⟩ := divisor_pieces poly valid
  refine ⟨parts, ?_, ?_, zeros⟩
  · rw [two_mul]
    exact small.trans (Nat.add_le_add outer (inner_iff.mp inner))
  · intro part member
    obtain ⟨irred, divides⟩ := divisors part member
    exact ⟨irred, (natDegree_le_of_dvd divides valid).trans outer,
      inner_of_dvd valid inner divides⟩

end Jacobsthal.Grid
