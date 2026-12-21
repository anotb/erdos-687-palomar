-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import H2ANT.DirichletLFunctions.ZeroFreeRegion

@[expose] public section

open H2ANT.DirichletLFunctions

namespace Jacobsthal.Effective

theorem log_sq_le_self {value : ℝ} (hvalue : 1 < value) :
    Real.log value ^ 2 ≤ value := by
  have hpos : 0 < value := zero_lt_one.trans hvalue
  have hhalf := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt value / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hpos.le] at hhalf
  have hroot : Real.log value ≤ Real.sqrt value := by
    linarith only [hhalf, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact (pow_le_pow_left₀ (Real.log_pos hvalue).le hroot 2).trans_eq (Real.sq_sqrt hpos.le)

theorem gap_of_lower {f : ℕ} [NeZero f] (hf : 2 ≤ f) {χ : DirichletCharacter ℂ f}
    (hne : χ ≠ 1) (lower : 9 / (32 * (f : ℝ)) ≤ (DirichletCharacter.LFunction χ 1).re)
    {β : ℝ} (hβ : β < 1) (zero : DirichletCharacter.LFunction χ (β : ℂ) = 0) :
    1 / (256 * (f : ℝ) * Real.log ((f : ℝ) + 2) ^ 2) ≤ 1 - β := by
  have hfReal : (2 : ℝ) ≤ f := by exact_mod_cast hf
  have harg : 1 < (f : ℝ) + 2 := by linarith only [hfReal]
  have hlog := Real.log_pos harg
  by_cases hnear : 1 - 1 / (4 * Real.log ((f : ℝ) + 2)) ≤ β
  · have hmvt := (convex_Icc β 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ : ℝ ↦ DirichletCharacter.LFunction χ (σ : ℂ))
      (f' := fun σ : ℝ ↦ deriv (DirichletCharacter.LFunction χ) (σ : ℂ))
      (fun σ _ ↦ (DirichletCharacter.differentiable_LFunction hne
        (σ : ℂ)).hasDerivAt.comp_ofReal.hasDerivWithinAt)
      (fun σ (hσ : σ ∈ Set.Icc β 1) ↦ norm_deriv_LFunction_near_one_explicit hf hne σ
        (hnear.trans hσ.1) hσ.2)
      (Set.left_mem_Icc.mpr hβ.le) (Set.right_mem_Icc.mpr hβ.le)
    simp only [Complex.ofReal_one, zero, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr hβ.le)]
      at hmvt
    calc
      _ = (9 / (32 * (f : ℝ))) / (72 * Real.log ((f : ℝ) + 2) ^ 2) := by ring
      _ ≤ 1 - β := by
        rw [div_le_iff₀ (by positivity), mul_comm (1 - β)]
        exact lower.trans ((Complex.re_le_norm _).trans hmvt)
  · have large : 1 ≤ Real.log ((f : ℝ) + 2) :=
      (Real.le_log_iff_exp_le (zero_lt_one.trans harg)).mpr (by
        linarith only [Real.exp_one_lt_three, hfReal])
    calc
      _ ≤ 1 / (4 * Real.log ((f : ℝ) + 2)) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [sq]
        exact mul_le_mul (by linarith only [hfReal]) (le_mul_of_one_le_left hlog.le large)
          hlog.le (by positivity)
      _ ≤ 1 - β := by linarith only [hnear]

end Jacobsthal.Effective
