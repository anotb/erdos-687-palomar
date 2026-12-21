-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCommonPaths

@[expose] public section

open Finset
open scoped Classical

namespace Jacobsthal.Signed.Boundary

noncomputable def visit (slope upper height tick : ℝ) :=
  if tick ≤ upper * height then min 1 (1 / 2 + slope * (tick / height)) else 0

theorem visit_nonneg {slope upper height tick : ℝ} (pos : 0 < slope) (high : 0 < height)
    (positive : 0 < tick) : 0 ≤ visit slope upper height tick := by
  unfold visit
  exact ite_nonneg (le_min zero_le_one (by positivity)) le_rfl

theorem visit_le_one (slope upper height tick : ℝ) : visit slope upper height tick ≤ 1 := by
  unfold visit
  split
  · exact min_le_left _ _
  · exact zero_le_one

theorem visit_half {slope upper height tick : ℝ} (pos : 0 < slope) (high : 0 < height)
    (positive : 0 < tick) (inside : tick ≤ upper * height) :
    1 / 2 ≤ visit slope upper height tick := by
  rw [visit, ite_eq_left inside]
  exact le_min (by norm_num) (le_add_of_nonneg_right (by positivity))

theorem visit_step {Index : Type} [Fintype Index] (law : Paths.Law Index) (next : Index → ℝ)
    {slope upper height tick : ℝ} (pos : 0 < slope) (high : 0 < height) (positive : 0 < tick)
    (shrink : ∀ index, 0 < next index ∧ next index ≤ 0.61 * height)
    (jump : 4 * slope * (tick / height) < 1 →
      law.prob (fun index => upper * next index < tick) ≤ slope / 2 * (tick / height)) :
    visit slope upper height tick ≤
      (if 1 ≤ 4 * slope * (tick / height) ∧ tick ≤ upper * height then 1 else 0) +
        ∑ index, law.weight index * visit slope upper (next index) tick := by
  have nonneg (index : Index) : 0 ≤ law.weight index * visit slope upper (next index) tick :=
    mul_nonneg (law.nonneg index) (visit_nonneg pos (shrink index).1 positive)
  have total := sum_nonneg (s := univ) (fun index _ => nonneg index)
  by_cases inside : tick ≤ upper * height
  · by_cases large : 1 ≤ 4 * slope * (tick / height)
    · rw [ite_eq_left (And.intro large inside)]
      exact (visit_le_one _ _ _ _).trans (le_add_of_nonneg_right total)
    have small := lt_of_not_ge large
    let target := 1 / 2 + 1.5 * slope * (tick / height)
    have cap : target ≤ 1 := by unfold target; linarith only [small]
    have average : target ≤ law.prob (fun index => upper * next index < tick) +
        ∑ index, law.weight index * visit slope upper (next index) tick := by
      calc
        target = ∑ index, law.weight index * target := by rw [← sum_mul, law.total, one_mul]
        _ ≤ _ := by
          unfold Paths.Law.prob
          rw [← sum_add_distrib]
          apply sum_le_sum
          intro index _
          by_cases skipped : upper * next index < tick
          · rw [ite_eq_left skipped]
            exact (mul_le_of_le_one_right (law.nonneg index) cap).trans
              (le_add_of_nonneg_right (nonneg index))
          rw [ite_eq_right skipped, zero_add]
          apply mul_le_mul_of_nonneg_left _ (law.nonneg index)
          rw [visit, ite_eq_left (le_of_not_gt skipped)]
          refine le_min cap ?_
          have gain : 1.5 * (tick / height) ≤ tick / next index := by
            rw [← mul_div_assoc, div_le_div_iff₀ high (shrink index).1]
            linarith only [mul_le_mul_of_nonneg_left (shrink index).2 positive.le,
              mul_pos positive high]
          unfold target
          linarith only [mul_le_mul_of_nonneg_left gain pos.le]
    have inactive : ¬ (1 ≤ 4 * slope * (tick / height) ∧ tick ≤ upper * height) :=
      fun active => large active.1
    rw [ite_eq_right inactive, zero_add, visit, ite_eq_left inside]
    refine (min_le_right _ _).trans ?_
    unfold target at average
    linarith only [average, jump small]
  · have inactive : ¬ (1 ≤ 4 * slope * (tick / height) ∧ tick ≤ upper * height) :=
      fun active => inside active.2
    rw [visit, ite_eq_right inside, ite_eq_right inactive, zero_add]
    exact total

end Jacobsthal.Signed.Boundary
