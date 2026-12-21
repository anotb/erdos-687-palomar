-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSampleRow
public import JacobsthalProgression
public import JacobsthalBandSieve

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary Spectrum

theorem replace_term {width origin step prime : ℕ} (candidate : ℕ) (table : ℕ → ℕ)
    {part : Finset ℕ} (inside : origin < step) (free : Squarefree step)
    (labels : ∀ other ∈ step.primeFactors, origin % other = table other % other)
    (subset : step.primeFactors ⊆ part) (valid : ∀ other ∈ part, Nat.Prime other)
    (factor : ℝ) :
    |factor * discrepancy width table prime candidate part -
      centered (range (lengthOf width origin step)) (along origin step prime)
        (fun point => factor * Square.hit table (origin + step * point) part) prime candidate| ≤
      |factor| / prime := by
  have support (point : ℕ) (nonzero : Square.hit table point part ≠ 0) :=
    hit_core inside free labels subset nonzero
  have count := progression_sum (width := width) inside (fun point => Square.hit table point part) support
  have restricted :
      (∑ point ∈ (range width).filter (fun point => point % prime = candidate),
        Square.hit table point part) =
      ∑ point ∈ (range (lengthOf width origin step)).filter (fun point =>
        along origin step prime point = candidate), Square.hit table (origin + step * point) part := by
    rw [sum_filter, sum_filter]
    refine progression_sum inside _ ?_
    intro point nonzero
    apply support
    intro zero
    exact nonzero (by simp [zero])
  have round : |(∑ point ∈ range width, Square.hit table point part) -
      width * Square.reference part| ≤ 1 := by
    unfold Square.hit Square.reference
    rw [sum_boole, ← div_eq_mul_inv]
    exact Signed.intersection_bound part table width valid
  rw [discrepancy, centered, classSum, ← mul_sum, ← mul_sum, ← restricted, ← count]
  calc
    _ = |factor * ((∑ point ∈ range width, Square.hit table point part) -
        width * Square.reference part) / prime| := by
      congr 1
      ring
    _ ≤ _ := by
      rw [abs_div, abs_mul, abs_of_nonneg (a := (prime : ℝ)) (Nat.cast_nonneg prime)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) round) (Nat.cast_nonneg _)

variable {chosen : Finset ℕ} {ell : ℝ} {width start origin prime : ℕ} {table : ℕ → ℕ}
  {group : GroupKey (depth ell)} {draw : Lists.Draw (depth ell) (samples ell)}

theorem replace_row (eligible : Extension ell (log width) (log start) chosen)
    (large : 10 ^ 24 ≤ ell) (inside : origin < group.1)
    (labels : ∀ other ∈ group.1.primeFactors, origin % other = table other % other)
    (choice : Lists.Choice (depth ell) (samples ell)) (candidate : ℕ) :
    |entry chosen ell width start table group (selected draw choice) prime candidate -
      centered (range (lengthOf width origin group.1)) (along origin group.1 prime)
        (sampleRow chosen ell width start table group draw origin choice) prime candidate| ≤
      exp (gain ell / 20) / prime := by
  by_cases possible : ∃ part ∈ family chosen ell width start,
      key ell part = group ∧ chooseTuple ell part = selected draw choice
  · obtain ⟨part, member, same, equal⟩ := possible
    have row : sampleRow chosen ell width start table group draw origin choice =
        fun point => Square.coefficient chosen part * Square.hit table (origin + group.1 * point) part := by
      funext point
      exact groupValue_eq _ (key_unique eligible large) member same equal
    rw [row, entry, groupValue_eq _ (key_unique eligible large) member same equal]
    obtain ⟨free, factorsEq, _⟩ := core_spec eligible member
    rw [same] at free factorsEq
    have sub : group.1.primeFactors ⊆ part := factorsEq ▸ sdiff_subset
    exact (replace_term candidate table inside free labels sub
      (fun _ present => Square.pool_prime (Square.active_inside (mem_filter.mp member).1 present)) _).trans
        (div_le_div_of_nonneg_right (mem_filter.mp member).2.2.2 (Nat.cast_nonneg _))
  have row : sampleRow chosen ell width start table group draw origin choice = fun _ => 0 :=
    funext fun _ => groupValue_zero _ possible
  rw [row, entry, groupValue_zero _ possible]
  simp only [centered, classSum, sum_const_zero, zero_div, sub_zero, abs_zero]
  positivity

end Jacobsthal.Cartesian
