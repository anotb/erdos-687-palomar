-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import EffectiveKernelDefs
public import Mathlib.NumberTheory.LSeries.Nonvanishing

@[expose] public section

noncomputable section
namespace Jacobsthal.Effective

open Finset
open scoped ComplexOrder

variable {f : ℕ} {χ : DirichletCharacter ℂ f}

private lemma zetaMul_eq_divisors (χ : DirichletCharacter ℂ f) (num : ℕ) :
    χ.zetaMul num = ∑ divisor ∈ num.divisors, χ divisor := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
  refine sum_congr rfl fun divisor hdivisor => ?_
  simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hdivisor).ne']

private lemma one_le_zetaMul_prime_even (hχ : χ ^ 2 = 1) {prime : ℕ}
    (hprime : prime.Prime) (exponent : ℕ) :
    1 ≤ χ.zetaMul (prime ^ (2 * exponent)) := by
  rw [zetaMul_eq_divisors, Nat.sum_divisors_prime_pow hprime]
  simp only [Nat.cast_pow, map_pow]
  by_cases hneg : χ prime = -1
  · simp only [hneg, neg_one_geom_sum, Nat.not_even_two_mul_add_one, ↓reduceIte, le_refl]
  have hnonneg : 0 ≤ χ prime := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ prime with hzero | hone | hminus
    · exact hzero.ge
    · exact hone.symm ▸ zero_le_one
    · exact (hneg hminus).elim
  rw [sum_range_succ', pow_zero]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => pow_nonneg hnonneg _)

private lemma one_le_zetaMul_square (hχ : χ ^ 2 = 1) {root : ℕ} (hroot : 0 < root) :
    1 ≤ χ.zetaMul (root ^ 2) := by
  rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _ (pow_ne_zero 2 hroot.ne'),
    Finsupp.prod]
  refine one_le_prod₀ fun prime hprime => ?_
  have hp := Nat.prime_of_mem_primeFactors hprime
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact one_le_zetaMul_prime_even hχ hp _

private lemma sqKernel_eq_multiples (bound : ℕ) {step : ℕ} (hstep : 0 < step) :
    sqKernel ((step : ℝ) / bound) =
      ∑ num ∈ Ioc 0 bound, if step ∣ num then (1 - (num : ℝ) / bound) ^ 2 else 0 := by
  rw [sqKernel, one_div, inv_div, Nat.floor_div_eq_div, ← sum_filter]
  refine sum_bij' (fun idx _ => idx * step) (fun num _ => num / step) ?_ ?_ ?_ ?_ ?_
  · intro idx hidx
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hidx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hpos hstep,
      (Nat.le_div_iff_mul_le hstep).mp hle⟩, dvd_mul_left _ _⟩
  · intro num hnum
    obtain ⟨hmem, hdvd⟩ := mem_filter.mp hnum
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hmem
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hdvd) hstep,
      Nat.div_le_div_right hle⟩
  · exact fun idx _ => Nat.mul_div_cancel idx hstep
  · exact fun _ hnum => Nat.div_mul_cancel (mem_filter.mp hnum).2
  · intro idx _
    rw [Nat.cast_mul, mul_div_assoc]

private lemma convolution_eq (χ : DirichletCharacter ℂ f) (bound : ℕ) :
    (∑ divisor ∈ Ioc 0 bound, (χ divisor).re * sqKernel ((divisor : ℝ) / bound)) =
      ∑ num ∈ Ioc 0 bound, (χ.zetaMul num).re * (1 - (num : ℝ) / bound) ^ 2 := by
  calc
    _ = ∑ divisor ∈ Ioc 0 bound, ∑ num ∈ Ioc 0 bound,
          if divisor ∣ num then (χ divisor).re * (1 - (num : ℝ) / bound) ^ 2 else 0 := by
      refine sum_congr rfl fun divisor hdivisor => ?_
      rw [sqKernel_eq_multiples bound (mem_Ioc.mp hdivisor).1, mul_sum]
      simp only [mul_ite, mul_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun num hnum => ?_
      have hfilter : {divisor ∈ Ioc 0 bound | divisor ∣ num} = num.divisors := by
        ext divisor
        rw [mem_filter, mem_Ioc, Nat.mem_divisors]
        obtain ⟨hpos, hle⟩ := mem_Ioc.mp hnum
        exact ⟨fun hd => ⟨hd.2, hpos.ne'⟩,
          fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hpos, (Nat.le_of_dvd hpos hd.1).trans hle⟩,
            hd.1⟩⟩
      rw [← sum_filter, hfilter, ← sum_mul, zetaMul_eq_divisors, Complex.re_sum]

private theorem square_polynomial (scale : ℝ) (count : ℕ) :
    (∑ root ∈ Ioc 0 count, (1 - (root : ℝ) ^ 2 / scale) ^ 2) =
      (count : ℝ) - count * (count + 1 : ℝ) * (2 * count + 1) / 3 / scale +
      count * (count + 1 : ℝ) * (2 * count + 1) *
        (3 * (count : ℝ) ^ 2 + 3 * count - 1) / 30 / scale ^ 2 := by
  induction count with
  | zero => simp
  | succ count previous =>
    rw [sum_Ioc_succ_top (Nat.zero_le count), previous]
    push_cast
    ring

theorem square_weight (hf : 3 ≤ f) :
    7 * (f : ℝ) / 8 ≤ ∑ root ∈ Ioc 0 (2 * f),
      (1 - ((root ^ 2 : ℕ) : ℝ) / ((4 * f ^ 2 : ℕ) : ℝ)) ^ 2 := by
  have large : (3 : ℝ) ≤ f := by exact_mod_cast hf
  have pos : (0 : ℝ) < f := by linarith only [large]
  have unit : 1 ≤ (f : ℝ) ^ 3 := one_le_pow₀ (by linarith only [large])
  have small : 1 / (240 * (f : ℝ) ^ 3) ≤ 1 / 240 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [unit])
  simp only [Nat.cast_pow]
  rw [square_polynomial]
  push_cast
  calc
    _ ≤ 16 * (f : ℝ) / 15 - 1 / 2 - 1 / (240 * (f : ℝ) ^ 3) := by
      linarith only [small, large]
    _ = _ := by field_simp; ring

theorem convolution_lower (hf : 3 ≤ f) (hχ : χ ^ 2 = 1) :
    7 * (f : ℝ) / 8 ≤ ∑ d ∈ Ioc (0 : ℕ) (4 * f ^ 2),
      (χ d).re * sqKernel ((d : ℝ) / (4 * (f : ℝ) ^ 2)) := by
  have hcast : ((4 * f ^ 2 : ℕ) : ℝ) = 4 * (f : ℝ) ^ 2 := by norm_cast
  rw [← hcast, convolution_eq]
  refine (square_weight hf).trans (sum_le_sum_of_injOn (fun root : ℕ => root ^ 2)
    (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)).injOn ?_ ?_ ?_)
  · intro num hnum
    obtain ⟨root, hroot, rfl⟩ := mem_image.mp hnum
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hroot
    refine mem_Ioc.mpr ⟨pow_pos hpos 2, ?_⟩
    simpa only [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] using Nat.pow_le_pow_left hle 2
  · intro root hroot
    have hcoeff : 1 ≤ (χ.zetaMul (root ^ 2)).re :=
      (Complex.le_def.mp (one_le_zetaMul_square hχ (mem_Ioc.mp hroot).1)).1
    exact le_mul_of_one_le_left (sq_nonneg _) hcoeff
  · intro num _ _
    exact mul_nonneg (Complex.nonneg_iff.mp (DirichletCharacter.zetaMul_nonneg hχ num)).1
      (sq_nonneg _)

end Jacobsthal.Effective
