-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import EffectiveAbel
public import EffectiveConvolution
public import EffectiveSeries
public import EffectiveRealGap

@[expose] public section

open Finset Filter H2ANT.DirichletLFunctions
open scoped Topology

namespace Jacobsthal.Effective

variable {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}

theorem compact_lower (real : IsReal χ) (hne : χ ≠ 1) :
    9 / (32 * (f : ℝ)) ≤ (DirichletCharacter.LFunction χ 1).re := by
  let size := 4 * f ^ 2
  have hf : (0 : ℝ) < f := Nat.cast_pos.mpr (NeZero.pos f)
  have sizeEq : (size : ℝ) = 4 * (f : ℝ) ^ 2 := by unfold size; push_cast; rfl
  have positive : (0 : ℝ) < size := by rw [sizeEq]; positivity
  have main := convolution_lower (three_le_level_of_ne_one hne) ((isReal_iff_sq_eq_one χ).mp real)
  rw [← sizeEq] at main
  have estimate : 7 * (f : ℝ) / 8 ≤
      (size : ℝ) / 3 * (DirichletCharacter.LFunction χ 1).re + f / 2 := by
    apply ge_of_tendsto (((series_at_one hne).const_mul ((size : ℝ) / 3)).add_const ((f : ℝ) / 2))
    filter_upwards [eventually_ge_atTop size] with n large
    have rem := (abs_le.mp (kernel_remainder (fun d ↦ (χ d).re)
      (Nat.cast_nonneg _) positive (real_prefix hne) n)).2
    refine main.trans ((kernel_truncation (fun d ↦ (χ d).re) large).trans_le ?_)
    refine le_trans ?_ (add_le_add le_rfl rem)
    rw [mul_sum, ← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun d hd ↦ ?_)
    have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_Ioc.mp hd).1
    unfold kernelError
    field_simp
    ring
  rw [sizeEq] at estimate
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hf
  linarith only [estimate]

theorem zero_gap_log (hf : 2 ≤ f) (real : IsReal χ) (hne : χ ≠ 1) {β : ℝ} (hβ : β < 1)
    (zero : DirichletCharacter.LFunction χ (β : ℂ) = 0) :
    1 / (256 * (f : ℝ) * Real.log (3 * (f : ℝ)) ^ 2) ≤ 1 - β := by
  have large : (2 : ℝ) ≤ f := by exact_mod_cast hf
  have pos : 1 < (f : ℝ) + 2 := by linarith only [large]
  have high := Real.log_pos pos
  refine le_trans ?_ (gap_of_lower hf hne (compact_lower real hne) hβ zero)
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ high.le
    (Real.log_le_log (zero_lt_one.trans pos) (by linarith only [large])) 2) (by positivity)

theorem zero_gap (hf : 2 ≤ f) (real : IsReal χ) (hne : χ ≠ 1) {β : ℝ} (hβ : β < 1)
    (zero : DirichletCharacter.LFunction χ (β : ℂ) = 0) :
    (1 / 4096 : ℝ) / (f : ℝ) ^ 2 ≤ 1 - β := by
  have large : (2 : ℝ) ≤ f := by exact_mod_cast hf
  have pos : 1 < 3 * (f : ℝ) := by linarith only [large]
  have high := Real.log_pos pos
  refine le_trans ?_ (zero_gap_log hf real hne hβ zero)
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine (mul_le_mul_of_nonneg_left (log_sq_le_self pos) (by positivity : 0 ≤ 256 * (f : ℝ))).trans ?_
  linarith only [sq_nonneg (f : ℝ)]

end Jacobsthal.Effective
