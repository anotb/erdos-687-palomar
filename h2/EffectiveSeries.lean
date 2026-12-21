-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import H2ANT.DirichletLFunctions.FunctionalEquation

@[expose] public section

open MeasureTheory Filter Finset H2ANT.DirichletLFunctions H2ANT.AnalyticTools.Summation
open scoped Topology

namespace Jacobsthal.Effective

variable {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}

theorem series_at_one (hne : χ ≠ 1) :
    Tendsto (fun n : ℕ ↦ ∑ d ∈ Ioc 0 n, (χ d).re / (d : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
  let partialSum := fun n : ℕ ↦ ∑ d ∈ Icc 1 n, χ d
  let integrand := fun t : ℝ ↦ partialSum ⌊t⌋₊ * (t : ℂ) ^ (-(1 : ℂ) - 1)
  have measurable : Measurable (fun t : ℝ ↦ partialSum ⌊t⌋₊) :=
    (measurable_from_top (f := partialSum)).comp Nat.measurable_floor
  have integrable : IntegrableOn integrand (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul (f : ℝ)
      |>.mono' (measurable.mul (Complex.continuous_ofReal.measurable.pow_const
        (-(1 : ℂ) - 1))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have pos : 0 < t := lt_trans zero_lt_one ht
    dsimp only [integrand]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos pos]
    rw [show (-(1 : ℂ) - 1).re = (-2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right (norm_sum_Icc_char_le_modulus hne _) (Real.rpow_nonneg pos.le _)
  have boundary : Tendsto (fun n : ℕ ↦ partialSum n / (n : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (f : ℝ) / (n : ℝ)) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_Icc_char_le_modulus hne n) (Nat.cast_nonneg _)
  have integral : Tendsto (fun n : ℕ ↦ ∫ t in (1 : ℝ)..(n : ℝ), integrand t)
      atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
    rw [LFunction_eq_mul_integral_of_zero_lt_re hne (s := (1 : ℂ)) (by simp), one_mul]
    exact intervalIntegral_tendsto_integral_Ioi 1 integrable tendsto_natCast_atTop_atTop
  have combined := (Complex.continuous_re.tendsto _).comp (boundary.add integral)
  rw [zero_add] at combined
  refine combined.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have eq := abel_summation_Icc_one_hasDerivAt (fun d ↦ χ d)
    (f := fun t : ℝ ↦ (t : ℂ) ^ (-(1 : ℂ)))
    (f' := fun t : ℝ ↦ -(1 : ℂ) * (t : ℂ) ^ (-(1 : ℂ) - 1)) hn'
    (fun t ht ↦ by
      have mem : (t : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [ht.1]))
      simpa [mul_comm] using (HasDerivAt.cpow_const (c := -(1 : ℂ))
        (hasDerivAt_id (t : ℂ)) mem).comp_ofReal)
    (ContinuousOn.mul continuousOn_const
      (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [ht.1]))))
  simp only [Nat.floor_natCast, Complex.ofReal_natCast, Complex.cpow_neg_one,
    ← div_eq_mul_inv, neg_one_mul, mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add] at eq
  have intervals : Ioc 0 n = Icc 1 n := by ext d; simp; omega
  change (partialSum n / (n : ℂ) + ∫ t in (1 : ℝ)..(n : ℝ), integrand t).re = _
  rw [intervals, ← show ∑ d ∈ Icc 1 n, χ d / (d : ℂ) =
    partialSum n / (n : ℂ) + ∫ t in (1 : ℝ)..(n : ℝ), integrand t from eq]
  simp only [Complex.re_sum, Complex.div_natCast_re]

theorem real_prefix (hne : χ ≠ 1) (n : ℕ) :
    |∑ d ∈ Ioc 0 n, (χ d).re| ≤ (f : ℝ) := by
  rw [show Ioc 0 n = Icc 1 n by ext d; simp; omega, ← Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans (norm_sum_Icc_char_le_modulus hne n)

end Jacobsthal.Effective
