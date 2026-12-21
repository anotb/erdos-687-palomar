-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCurvePaths

@[expose] public section

open Finset Real

namespace Jacobsthal.Grid

theorem spaced_sum {Sample : Type} {span root : ℕ} (points : Finset Sample)
    (value coord : Sample → ℕ) {floor : ℝ} (positive : 0 < span) (low : 0 < floor)
    (large : ∀ point ∈ points, floor ≤ value point)
    (fits : ∀ point ∈ points, coord point ≤ value point ∧ value point ≤ root)
    (unique : Set.InjOn (fun point => coord point / span) ↑points) :
    (∑ point ∈ points, 1 / (value point : ℝ)) ≤
      1 / floor + (1 + log (root + 1 : ℕ)) / span := by
  let slot (point : Sample) := coord point / span
  let charge (index : ℕ) : ℝ := if index = 0 then 1 / floor else 1 / (index : ℝ) / span
  change Set.InjOn slot ↑points at unique
  have inside : points.image slot ⊆ insert 0 (Icc 1 (root + 1)) := by
    intro index member
    obtain ⟨point, belongs, rfl⟩ := mem_image.mp member
    have bound : slot point ≤ root :=
      (Nat.div_le_self _ _).trans ((fits point belongs).1.trans (fits point belongs).2)
    rw [mem_insert, mem_Icc]
    omega
  calc
    _ ≤ ∑ point ∈ points, charge (slot point) := by
      refine sum_le_sum fun point member => ?_
      unfold charge
      split
      · exact one_div_le_one_div_of_le low (large point member)
      · rename_i nonzero
        have bound : slot point * span ≤ value point :=
          (Nat.div_mul_le_self _ _).trans (fits point member).1
        rw [div_div]
        apply one_div_le_one_div_of_le
        · exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero nonzero) positive
        · exact_mod_cast bound
    _ = ∑ index ∈ points.image slot, charge index := by rw [sum_image unique]
    _ ≤ ∑ index ∈ insert 0 (Icc 1 (root + 1)), charge index := by
      refine sum_le_sum_of_subset_of_nonneg inside fun index _ _ => ?_
      unfold charge
      split <;> positivity
    _ = 1 / floor + (harmonic (root + 1) : ℝ) / span := by
      rw [sum_insert (by simp), show charge 0 = 1 / floor by simp [charge]]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, sum_div]
      congr 1
      refine sum_congr rfl fun index member => ?_
      have nonzero : index ≠ 0 := Nat.ne_of_gt (mem_Icc.mp member).1
      simp only [charge, ite_eq_right nonzero, one_div]
    _ ≤ _ := add_le_add_right
      (div_le_div_of_nonneg_right (harmonic_le_one_add_log (root + 1)) (by positivity)) _

end Jacobsthal.Grid
