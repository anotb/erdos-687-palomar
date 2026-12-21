-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRetained

@[expose] public section

open Real

namespace Jacobsthal.Page

theorem exceptional_slope {beta lower upper : ℝ} (positive : 0 < beta)
    (left : 1 ≤ lower) (ordered : lower ≤ upper) :
    ∃ middle ∈ Set.Icc lower upper, exceptionalTerm beta upper - exceptionalTerm beta lower =
      (upper - lower) * exp (-(1 - beta) * log middle) := by
  rcases ordered.eq_or_lt with equal | strict
  · subst upper
    exact ⟨lower, ⟨le_rfl, le_rfl⟩, by simp⟩
  have lowerPos := zero_lt_one.trans_le left
  have derivative (point : ℝ) (inside : point ∈ Set.Icc lower upper) :
      HasDerivAt (exceptionalTerm beta) (point ^ (beta - 1)) point := by
    have power := Real.hasDerivAt_rpow_const (p := beta)
      (Or.inl (lowerPos.trans_le inside.1).ne')
    exact ((power.sub_const 1).div_const beta).congr_deriv
      (mul_div_cancel_left₀ _ positive.ne')
  obtain ⟨middle, inside, slope⟩ := exists_hasDerivAt_eq_slope (exceptionalTerm beta)
    (fun point => point ^ (beta - 1)) strict
    (fun point member => (derivative point member).continuousAt.continuousWithinAt)
    (fun point member => derivative point (Set.Ioo_subset_Icc_self member))
  refine ⟨middle, Set.Ioo_subset_Icc_self inside, ?_⟩
  have identity := (eq_div_iff (sub_pos.mpr strict).ne').mp slope
  rw [rpow_def_of_pos (lowerPos.trans inside.1),
    show log middle * (beta - 1) = -(1 - beta) * log middle by ring] at identity
  exact identity.symm.trans (mul_comm _ _)

theorem exceptional_ratio {beta lower upper : ℝ} (nonneg : 0 ≤ beta) (small : beta ≤ 1)
    (left : 1 ≤ lower) (ordered : lower ≤ upper) :
    ∃ ratio ∈ Set.Icc (0 : ℝ) 1, exceptionalTerm beta upper - exceptionalTerm beta lower =
      (upper - lower) * ratio := by
  rcases nonneg.eq_or_lt with equal | positive
  · subst beta
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [exceptionalTerm]⟩
  obtain ⟨middle, inside, identity⟩ := exceptional_slope positive left ordered
  refine ⟨_, ⟨(exp_pos _).le, ?_⟩, identity⟩
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr small)) (log_nonneg (left.trans inside.1)))

end Jacobsthal.Page
