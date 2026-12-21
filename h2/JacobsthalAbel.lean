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
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open Finset MeasureTheory

namespace Jacobsthal.Abel

private theorem integral_offset {density test : ℝ → ℝ} {lower upper : ℝ}
    (ordered : lower ≤ upper) (density_cont : ContinuousOn density (Set.Icc lower upper))
    (test_cont : ContinuousOn test (Set.Icc lower upper)) :
    (∫ real in lower..upper, density real * (test real - test upper)) =
      (∫ real in lower..upper, density real * test real) -
        (∫ real in lower..upper, density real) * test upper := by
  have variable_part : IntervalIntegrable (fun real => density real * test real) volume lower upper :=
    (density_cont.mul test_cont).intervalIntegrable_of_Icc ordered
  have constant_part : IntervalIntegrable (fun real => density real * test upper) volume lower upper :=
    (density_cont.mul (continuousOn_const (c := test upper))).intervalIntegrable_of_Icc ordered
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub variable_part constant_part, intervalIntegral.integral_mul_const]

private theorem integral_extend {density test : ℝ → ℝ} {lower upper stop : ℝ}
    (inside : stop ∈ Set.Icc lower upper)
    (density_cont : ContinuousOn density (Set.Icc lower upper))
    (density_nonneg : ∀ point ∈ Set.Icc lower upper, 0 ≤ density point)
    (test_cont : ContinuousOn test (Set.Icc lower upper))
    (test_nonneg : ∀ point ∈ Set.Icc lower upper, 0 ≤ test point) :
    (∫ real in lower..stop, density real * test real) ≤
      ∫ real in lower..upper, density real * test real := by
  have full : ContinuousOn (fun real => density real * test real) (Set.Icc lower upper) :=
    density_cont.mul test_cont
  have left := (full.mono (Set.Icc_subset_Icc_right inside.2)).intervalIntegrable_of_Icc
    (μ := volume) inside.1
  have right := (full.mono (Set.Icc_subset_Icc_left inside.1)).intervalIntegrable_of_Icc
    (μ := volume) inside.2
  rw [← intervalIntegral.integral_add_adjacent_intervals left right]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg inside.2 ?_)
  intro point member
  have included := Set.Icc_subset_Icc_left inside.1 member
  exact mul_nonneg (density_nonneg point included) (test_nonneg point included)

theorem weighted_le {Index : Type*} {atoms : Finset Index} {loc weight : Index → ℝ}
    {density test : ℝ → ℝ} {lower upper error : ℝ} (ordered : lower ≤ upper)
    (positions : ∀ index ∈ atoms, loc index ∈ Set.Icc lower upper)
    (weights : ∀ index ∈ atoms, 0 ≤ weight index) (error_nonneg : 0 ≤ error)
    (density_cont : ContinuousOn density (Set.Icc lower upper))
    (density_nonneg : ∀ point ∈ Set.Icc lower upper, 0 ≤ density point)
    (test_cont : ContinuousOn test (Set.Icc lower upper))
    (test_nonneg : ∀ point ∈ Set.Icc lower upper, 0 ≤ test point)
    (decreasing : AntitoneOn test (Set.Icc lower upper))
    (prefix_bound : ∀ point ∈ Set.Icc lower upper,
      (∑ index ∈ atoms with loc index ≤ point, weight index) ≤
        (∫ real in lower..point, density real) + error) :
    (∑ index ∈ atoms, weight index * test (loc index)) ≤
      (∫ real in lower..upper, density real * test real) + error * test lower := by
  classical
  induction atoms using Finset.strongInductionOn generalizing test upper with
  | _ atoms descend =>
    by_cases inhabited : atoms.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp inhabited, sum_empty]
      exact add_nonneg (intervalIntegral.integral_nonneg ordered fun point member =>
        mul_nonneg (density_nonneg point member) (test_nonneg point member))
        (mul_nonneg error_nonneg (test_nonneg lower (Set.left_mem_Icc.mpr ordered)))
    obtain ⟨last, present, maximal⟩ := exists_max_image atoms loc inhabited
    have stop := positions last present
    have subset : Set.Icc lower (loc last) ⊆ Set.Icc lower upper := Set.Icc_subset_Icc_right stop.2
    have remaining : ∀ index ∈ atoms.erase last, loc index ∈ Set.Icc lower (loc last) := by
      intro index member
      have included := mem_of_mem_erase member
      exact ⟨(positions index included).1, maximal index included⟩
    have shifted : ContinuousOn (fun point => test point - test (loc last)) (Set.Icc lower (loc last)) :=
      (test_cont.mono subset).sub continuousOn_const
    have reduced := descend (atoms.erase last) (erase_ssubset present)
      (test := fun point => test point - test (loc last)) (upper := loc last) stop.1 remaining
      (fun index member => weights index (mem_of_mem_erase member)) (density_cont.mono subset)
      (fun point member => density_nonneg point (subset member)) shifted
      (fun _ member => sub_nonneg.mpr (decreasing (subset member) stop member.2))
      (fun _ first _ second order => sub_le_sub
        (decreasing (subset first) (subset second) order) le_rfl) (by
        intro point member
        refine le_trans ?_ (prefix_bound point (subset member))
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _))
          fun index belongs _ => weights index (mem_filter.mp belongs).1)
    have total := prefix_bound (loc last) stop
    rw [filter_eq_self.mpr maximal] at total
    have restore := sum_erase_add atoms (fun index => weight index * (test (loc index) - test (loc last))) present
    simp only [sub_self, mul_zero, add_zero] at restore
    rw [restore, integral_offset stop.1 (density_cont.mono subset) (test_cont.mono subset)] at reduced
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at reduced
    have base := mul_le_mul_of_nonneg_right total (test_nonneg _ stop)
    have increase := integral_extend stop density_cont density_nonneg test_cont test_nonneg
    linarith only [reduced, base, increase]

end Jacobsthal.Abel
