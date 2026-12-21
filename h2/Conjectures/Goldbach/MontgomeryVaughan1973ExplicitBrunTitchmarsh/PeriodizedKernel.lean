-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.LargeSieve

@[expose] public section

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.SieveMethods.LargeSieve, Apache License 2.0. -/
noncomputable section

open Complex Real Finset MeasureTheory Filter

open scoped Topology Matrix ArithmeticFunction.Moebius Classical InnerProductSpace



open AnalyticNumberTheory.PrimeDistribution

open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.SieveMethods

 

private theorem cesaro_tendsto_complex {s : ℕ → ℂ} {L : ℂ}
    (hs : Filter.Tendsto s Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun K : ℕ => (((2 * K + 1 : ℕ) : ℂ))⁻¹ * ∑ M ∈ Finset.range (2 * K + 1), s M)
      Filter.atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  obtain ⟨N0, hN0⟩ := hs (ε / 2) (by positivity)
  let B : ℝ := ∑ M ∈ Finset.range N0, ‖s M - L‖
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨K0, hK0⟩ := exists_nat_gt (B / ε)
  refine ⟨max N0 K0, fun K hK => ?_⟩
  have hK_K0 : K0 ≤ K := (le_max_right N0 K0).trans hK
  have hK_N0 : N0 ≤ 2 * K + 1 := by omega
  let D : ℝ := (2 * K + 1 : ℕ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hdiff : (((2 * K + 1 : ℕ) : ℂ))⁻¹ * ∑ M ∈ Finset.range (2 * K + 1), s M - L =
      ((D : ℂ)⁻¹) * ∑ M ∈ Finset.range (2 * K + 1), (s M - L) := by
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hDE : ((2 * K + 1 : ℕ) : ℂ) = (D : ℂ) := by simp [D]
    have hcard : ((Finset.range (2 * K + 1)).card : ℂ) = (D : ℂ) := by
      simp [D]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hDE]
    field_simp [hDc]
  rw [dist_eq_norm, hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD_pos.le]
  have hsplit : ∑ M ∈ Finset.range (2 * K + 1), ‖s M - L‖ =
      B + ∑ M ∈ Finset.Ico N0 (2 * K + 1), ‖s M - L‖ := by
    rw [← Finset.sum_range_add_sum_Ico (fun M => ‖s M - L‖) hK_N0]
  have hnorm_sum : ‖∑ M ∈ Finset.range (2 * K + 1), (s M - L)‖ ≤
      ∑ M ∈ Finset.range (2 * K + 1), ‖s M - L‖ := norm_sum_le _ _
  have htail : ∑ M ∈ Finset.Ico N0 (2 * K + 1), ‖s M - L‖ ≤ D * (ε / 2) := by
    calc
      ∑ M ∈ Finset.Ico N0 (2 * K + 1), ‖s M - L‖
          ≤ ∑ _M ∈ Finset.Ico N0 (2 * K + 1), (ε / 2) := by
            refine Finset.sum_le_sum fun M hM => ?_
            have hMge : N0 ≤ M := (Finset.mem_Ico.mp hM).1
            exact le_of_lt (by simpa [dist_eq_norm] using hN0 M hMge)
      _ = (((2 * K + 1 - N0 : ℕ) : ℝ)) * (ε / 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ D * (ε / 2) := by
            have hle : ((2 * K + 1 - N0 : ℕ) : ℝ) ≤ D := by
              dsimp [D]; exact_mod_cast Nat.sub_le (2 * K + 1) N0
            exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hB_lt : B < D * (ε / 2) := by
    have hK0_lt : B / ε < K0 := hK0
    have hK_lt : B / ε < (K : ℝ) := hK0_lt.trans_le (by exact_mod_cast hK_K0)
    have hB_lt' : B < K * ε := (div_lt_iff₀ hε).mp hK_lt
    have hKD : K * ε ≤ D * (ε / 2) := by
      dsimp [D]
      push_cast
      nlinarith
    exact hB_lt'.trans_le hKD
  calc
    (D⁻¹) * ‖∑ M ∈ Finset.range (2 * K + 1), (s M - L)‖
        ≤ D⁻¹ * (B + D * (ε / 2)) := by
          gcongr
          exact hnorm_sum.trans (hsplit.symm ▸ add_le_add (le_refl B) htail)
    _ < D⁻¹ * (D * (ε / 2) + D * (ε / 2)) := by gcongr
    _ = ε := by field_simp [hD_pos.ne']; ring

private theorem zpow_neg_one_pow_neg (m : ℤ) : ((-1 : ℂ) ^ (-m)) = (-1 : ℂ) ^ m := by
  rw [zpow_neg]
  have h : (-1 : ℂ) ^ m = 1 ∨ (-1 : ℂ) ^ m = -1 := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul]
      norm_num
    · right
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one]
      norm_num
  rcases h with h1 | h2
  · rw [h1, inv_one]
  · rw [h2]; norm_num

private theorem sum_Icc_sub_eq_cesaro (f : ℤ → ℂ) (K : ℕ) :
    ∑ k1 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k2 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k1 - k2) =
      ∑ M ∈ Finset.range (2 * K + 1), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m := by
  have h1 :
      ∑ k1 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k2 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k1 - k2) =
        ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          (((2 * K + 1 - m.natAbs : ℕ) : ℂ)) * f m := by
    let S := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hcard : ∀ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
        (S.filter fun k1 => k1 - m ∈ S).card = 2 * K + 1 - m.natAbs := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hmabs : m.natAbs ≤ 2 * K := by omega
      have heq : S.filter (fun k1 => k1 - m ∈ S) =
          Finset.Icc (max (-(K : ℤ)) (m - (K : ℤ))) (min (K : ℤ) ((K : ℤ) + m)) := by
        ext x
        simp only [Finset.mem_filter, S, Finset.mem_Icc, le_min_iff, max_le_iff]
        omega
      rw [heq, Int.card_Icc]
      omega
    have hrhs_expand :
        ∑ k1 ∈ S, ∑ k2 ∈ S, f (k1 - k2) =
          ∑ k1 ∈ S, ∑ k2 ∈ S,
            ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
              (if k1 - k2 = m then f m else 0) := by
      refine Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 => ?_
      rw [Finset.sum_eq_single (k1 - k2)]
      · simp
      · intro m _ hm
        simp [hm.symm]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_Icc] at hk1 hk2 ⊢
        omega
    rw [hrhs_expand]
    calc
      ∑ k1 ∈ S, ∑ k2 ∈ S, ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          (if k1 - k2 = m then f m else 0)
          = ∑ k1 ∈ S, ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
              ∑ k2 ∈ S, (if k1 - k2 = m then f m else 0) := by
            refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
            ∑ k1 ∈ S, ∑ k2 ∈ S, (if k1 - k2 = m then f m else 0) := Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
            (((2 * K + 1 - m.natAbs : ℕ) : ℂ)) * f m := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hinner : ∑ k1 ∈ S, ∑ k2 ∈ S, (if k1 - k2 = m then f m else 0) =
                ∑ k1 ∈ S, (if k1 - m ∈ S then f m else 0) := by
              refine Finset.sum_congr rfl fun k1 _ => ?_
              by_cases hmem : k1 - m ∈ S
              · simp only [hmem, ↓reduceIte]
                rw [Finset.sum_eq_single (k1 - m)]
                · simp
                · intro k2 _ hk2
                  simp [show k1 - k2 ≠ m by omega]
                · intro hnot
                  exact absurd hmem hnot
              · simp only [hmem, ↓reduceIte]
                refine Finset.sum_eq_zero fun k2 hk2 => ?_
                have hne : k1 - k2 ≠ m := by
                  intro heq
                  apply hmem
                  have : k1 - m = k2 := by omega
                  rwa [this]
                simp [hne]
            rw [hinner, ← Finset.sum_filter, Finset.sum_const, hcard m hm, nsmul_eq_mul]
  have h2 :
      ∑ M ∈ Finset.range (2 * K + 1), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m =
        ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
          (((2 * K + 1 - m.natAbs : ℕ) : ℂ)) * f m := by
    have hsplit :
        ∑ M ∈ Finset.range (2 * K + 1), ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m =
          ∑ M ∈ Finset.range (2 * K + 1),
            ∑ m ∈ Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ),
              (if m.natAbs ≤ M then f m else 0) := by
      refine Finset.sum_congr rfl fun M hM => ?_
      have hMle : M ≤ 2 * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hM)
      have hsub : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆
          Finset.Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ) := by
        intro m hm
        rw [Finset.mem_Icc] at hm ⊢
        omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hmabs : m.natAbs ≤ 2 * K := by omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hfc : ((Finset.range (2 * K + 1)).filter fun M => m.natAbs ≤ M) =
        Finset.Ico m.natAbs (2 * K + 1) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfc, Nat.card_Ico, nsmul_eq_mul]
  exact h1.trans h2.symm

private theorem tendsto_sum_neg_one_pow_div {t : ℝ} (ht : ∀ k : ℤ, t ≠ (k : ℝ)) :
    Filter.Tendsto
      (fun M : ℕ => ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (-1 : ℂ) ^ m / ((t : ℂ) + (m : ℂ)))
      Filter.atTop (𝓝 ((Real.pi / Real.sin (Real.pi * t) : ℝ) : ℂ)) := by
  have ht2_mem : ((t / 2 : ℝ) : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [Complex.intCast_re, Complex.ofReal_re] at hre
    exact ht (2 * n) (by push_cast; linarith)
  have ht12_mem : (((t + 1) / 2 : ℝ) : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [Complex.intCast_re, Complex.ofReal_re] at hre
    exact ht (2 * n - 1) (by push_cast; linarith)
  have hcot_even := (summable_cotTerm ht2_mem).hasSum.tendsto_sum_nat
  have hcot_odd := (summable_cotTerm ht12_mem).hasSum.tendsto_sum_nat
  rw [← cot_series_rep' ht2_mem] at hcot_even
  rw [← cot_series_rep' ht12_mem] at hcot_odd
  have ht_ne : ∀ k : ℤ, (t : ℂ) + (k : ℂ) ≠ 0 := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.ofReal_re, Complex.intCast_re, Complex.zero_re] at hre
    exact ht (-k) (by push_cast; linarith)
  have hsum_even : ∀ N : ℕ,
      (1 / 2 : ℂ) * (1 / ((t / 2 : ℝ) : ℂ) + ∑ j ∈ Finset.range N, cotTerm ((t / 2 : ℝ) : ℂ) j) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k : ℤ) : ℂ)) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, neg_zero,
        Finset.Icc_self, Finset.sum_singleton, mul_zero, Int.cast_zero]
      have h0 : (t : ℂ) ≠ 0 := by simpa using ht_ne 0
      push_cast; field_simp [h0]
    | succ N ih =>
      have hterm_e : (1 / 2 : ℂ) * cotTerm ((t / 2 : ℝ) : ℂ) N =
          (1 : ℂ) / ((t : ℂ) + ((2 * (-((N + 1 : ℕ) : ℤ)) : ℤ) : ℂ)) +
            (1 : ℂ) / ((t : ℂ) + ((2 * ((N + 1 : ℕ) : ℤ) : ℤ) : ℂ)) := by
        dsimp [cotTerm]
        simp only [one_div, mul_add]
        rw [← mul_inv, ← mul_inv]
        congr 1 <;> congr 1 <;> [push_cast; push_cast] <;> ring
      have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih, hterm_e, hIcc, Finset.sum_insert,
        Finset.sum_insert]
      · push_cast; ring
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum_odd : ∀ N : ℕ,
      (1 / 2 : ℂ) * (1 / (((t + 1) / 2 : ℝ) : ℂ) +
          ∑ j ∈ Finset.range N, cotTerm (((t + 1) / 2 : ℝ) : ℂ) j) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ)) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, neg_zero,
        Finset.Icc_self, Finset.sum_singleton, mul_zero, zero_add, Int.cast_one]
      have h1 : (t : ℂ) + 1 ≠ 0 := by simpa using ht_ne 1
      have h1' : (((t + 1) / 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0; apply h1; push_cast at h0; linear_combination 2 * h0
      push_cast; field_simp [h1, h1']
    | succ N ih =>
      have hterm_o : (1 / 2 : ℂ) * cotTerm (((t + 1) / 2 : ℝ) : ℂ) N =
          (1 : ℂ) / ((t : ℂ) + ((2 * (-((N + 1 : ℕ) : ℤ)) + 1 : ℤ) : ℂ)) +
            (1 : ℂ) / ((t : ℂ) + ((2 * ((N + 1 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) := by
        dsimp [cotTerm]
        simp only [one_div, mul_add]
        rw [← mul_inv, ← mul_inv]
        congr 1 <;> congr 1 <;> [push_cast; push_cast] <;> ring
      have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih, hterm_o, hIcc, Finset.sum_insert,
        Finset.sum_insert]
      · push_cast; ring
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  let L : ℂ := ((Real.pi / Real.sin (Real.pi * t) : ℝ) : ℂ)
  have hlim_eq :
      (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ))) = L := by
    have hsin_nz : Real.sin (Real.pi * t) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hk' : k * Real.pi = Real.pi * (k : ℝ) := mul_comm _ _
      exact ht k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
    have hth : (Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ) + (Real.pi : ℂ) / 2 := by
      push_cast; ring
    have hsin2 : Complex.sin ((Real.pi : ℂ) * (t : ℂ)) =
        2 * Complex.sin ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) *
          Complex.cos ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) := by
      have := Complex.sin_two_mul ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))
      convert this using 2
      push_cast; ring
    have hsin_th : Complex.sin ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      apply hsin_nz
      have hc0 : Complex.sin ((Real.pi : ℂ) * (t : ℂ)) = 0 := by rw [hsin2, h0, mul_zero, zero_mul]
      have hre := congrArg Complex.re hc0
      rw [← Complex.ofReal_mul, Complex.sin_ofReal_re] at hre
      exact hre
    have hcos_th : Complex.cos ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) ≠ 0 := by
      intro h0
      apply hsin_nz
      have hc0 : Complex.sin ((Real.pi : ℂ) * (t : ℂ)) = 0 := by rw [hsin2, h0, mul_zero]
      have hre := congrArg Complex.re hc0
      rw [← Complex.ofReal_mul, Complex.sin_ofReal_re] at hre
      exact hre
    have htrig : Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) -
        Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ)) =
        2 / Complex.sin ((Real.pi : ℂ) * (t : ℂ)) := by
      rw [hth, Complex.cot, Complex.cot, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two, hsin2]
      have hid := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))
      field_simp [hsin_th, hcos_th]
      linear_combination hid
    calc
      (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ)))
          = (1 / 2 : ℂ) * (Real.pi : ℂ) *
              (Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) -
                Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ))) := by ring
      _ = (1 / 2 : ℂ) * (Real.pi : ℂ) * (2 / Complex.sin ((Real.pi : ℂ) * (t : ℂ))) := by rw [htrig]
      _ = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (t : ℂ)) := by ring
      _ = L := by dsimp [L]; rw [Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_sin]
  let T : ℕ → ℂ := fun N =>
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k : ℤ) : ℂ))) -
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ)))
  have hT_tendsto : Filter.Tendsto T Filter.atTop (𝓝 L) := by
    have hev0 := (hcot_even.const_add (1 / ((t / 2 : ℝ) : ℂ))).const_mul (1 / 2 : ℂ)
    have hodd0 := (hcot_odd.const_add (1 / (((t + 1) / 2 : ℝ) : ℂ))).const_mul (1 / 2 : ℂ)
    have hlim_hev : (1 / 2 : ℂ) * (1 / ((t / 2 : ℝ) : ℂ) +
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) - 1 / ((t / 2 : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))) := by ring
    have hlim_hodd : (1 / 2 : ℂ) * (1 / (((t + 1) / 2 : ℝ) : ℂ) +
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ)) -
          1 / (((t + 1) / 2 : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ))) := by ring
    rw [hlim_hev] at hev0
    rw [hlim_hodd] at hodd0
    have hev : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k : ℤ) : ℂ)))
        Filter.atTop (𝓝 ((1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ))))) :=
      hev0.congr (fun (N : ℕ) => hsum_even N)
    have hodd : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ)))
        Filter.atTop (𝓝 ((1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((t + 1) / 2 : ℝ) : ℂ))))) :=
      hodd0.congr (fun (N : ℕ) => hsum_odd N)
    have hdiff_t := hev.sub hodd
    rw [hlim_eq] at hdiff_t
    exact hdiff_t
  let S : ℕ → ℂ := fun M =>
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (-1 : ℂ) ^ m / ((t : ℂ) + (m : ℂ))
  have hS_even : ∀ N : ℕ, S (2 * N) = T N + (1 : ℂ) / ((t : ℂ) + ((2 * N + 1 : ℤ) : ℂ)) := by
    intro N
    dsimp [S, T]
    have hT_split :
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k : ℤ) : ℂ))) -
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ))) +
          (1 : ℂ) / ((t : ℂ) + ((2 * N + 1 : ℤ) : ℂ)) =
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ (2 * k) / ((t : ℂ) + ((2 * k : ℤ) : ℂ))) +
          (∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), (-1 : ℂ) ^ (2 * k + 1) / ((t : ℂ) + ((2 * k + 1 : ℤ) : ℂ))) := by
      have hpe : ∀ k : ℤ, (-1 : ℂ) ^ (2 * k) = 1 := fun k => by
        rw [zpow_mul]; norm_num
      have hpo : ∀ k : ℤ, (-1 : ℂ) ^ (2 * k + 1) = -1 := fun k => by
        rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one]; norm_num
      simp_rw [hpe, hpo, neg_div, Finset.sum_neg_distrib]
      have hIcc_top : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          insert (N : ℤ) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs =>
        arg 1; arg 2
        rw [hIcc_top, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast
      ring
    rw [hT_split]
    have hsplit_par : Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) =
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image (2 * ·)) ∪
          ((Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image (fun k => 2 * k + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; exact ⟨k, by omega, by ring⟩
        · right; exact ⟨k, by omega, rfl⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image (2 * ·))
        ((Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image (fun k => 2 * k + 1)) := by
      rw [Finset.disjoint_left]
      rintro m hm1 hm2
      rw [Finset.mem_image] at hm1 hm2
      rcases hm1 with ⟨k1, _, rfl⟩
      rcases hm2 with ⟨k2, _, h⟩
      omega
    push_cast
    rw [hsplit_par, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => by omega),
      Finset.sum_image (fun x _ y _ h => by omega)]
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one]
  have hdiff_bound : Filter.Tendsto (fun M : ℕ => S M - T (M / 2)) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M0, hM0⟩ := exists_nat_gt (|t| + 3 / ε + 4)
    refine ⟨M0, fun M hM => ?_⟩
    rw [dist_zero_right]
    have hMgt : |t| + 3 / ε + 4 < (M : ℝ) := hM0.trans_le (by exact_mod_cast hM)
    have hsub_eq : S M - T (M / 2) =
        if Even M then (1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ))
        else (1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) +
          (-1 : ℂ) ^ (-(M : ℤ)) / ((t : ℂ) + (-(M : ℤ) : ℂ)) +
          (-1 : ℂ) ^ (M : ℤ) / ((t : ℂ) + ((M : ℤ) : ℂ)) := by
      rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev : Even (k + k) := ⟨k, rfl⟩
        have hdiv : (k + k) / 2 = k := by omega
        simp only [hev, ↓reduceIte, hdiv]
        rw [show k + k = 2 * k by omega, hS_even k]
        ring
      · have hodd : ¬ Even (2 * k + 1) := by
          rintro ⟨j, hj⟩; omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [hodd, ↓reduceIte, hdiv]
        have hIcc : Finset.Icc (-(2 * (k : ℤ) + 1)) (2 * (k : ℤ) + 1) =
            insert (-(2 * (k : ℤ) + 1))
              (insert (2 * (k : ℤ) + 1) (Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ)))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hS1 : S (2 * k + 1) = S (2 * k) +
            (-1 : ℂ) ^ (-(2 * (k : ℤ) + 1)) / ((t : ℂ) + (-(2 * (k : ℤ) + 1) : ℂ)) +
            (-1 : ℂ) ^ (2 * (k : ℤ) + 1) / ((t : ℂ) + ((2 * (k : ℤ) + 1 : ℤ) : ℂ)) := by
          dsimp [S]
          push_cast
          rw [hIcc, Finset.sum_insert, Finset.sum_insert]
          · push_cast; ring
          · simp only [Finset.mem_Icc]; omega
          · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hS1, hS_even k]
        push_cast
        ring
    have hM_sub_pos : 0 < (M : ℝ) - |t| := by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hε]
    have hinv_le : ∀ z : ℤ, (M : ℝ) ≤ |(z : ℝ)| →
        ‖(1 : ℂ) / ((t : ℂ) + (z : ℂ))‖ ≤ ((M : ℝ) - |t|)⁻¹ := by
      intro z hz
      rw [one_div, norm_inv, ← Complex.ofReal_intCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs]
      have hge : (M : ℝ) - |t| ≤ |t + (z : ℝ)| := by
        have htri : |(z : ℝ)| ≤ |t + (z : ℝ)| + |t| := by
          calc
            |(z : ℝ)| = |(t + (z : ℝ)) + (-t)| := by ring_nf
            _ ≤ |t + (z : ℝ)| + |-t| := abs_add_le _ _
            _ = |t + (z : ℝ)| + |t| := by rw [abs_neg]
        linarith
      exact inv_anti₀ hM_sub_pos hge
    have hterm_le : ∀ (sgn z : ℤ), (M : ℝ) ≤ |(z : ℝ)| →
        ‖(-1 : ℂ) ^ sgn / ((t : ℂ) + (z : ℂ))‖ ≤ ((M : ℝ) - |t|)⁻¹ := by
      intro sgn z hz
      have h1 : ‖(-1 : ℂ) ^ sgn‖ = 1 := by
        rcases Int.even_or_odd sgn with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [← two_mul, zpow_mul]; norm_num
        · rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one]; norm_num
      rw [norm_div, h1, ← one_div]
      simpa using hinv_le z hz
    have hz1 : (M : ℝ) ≤ |((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ)| := by
      have hle : (M : ℤ) ≤ 2 * ((M / 2 : ℕ) : ℤ) + 1 := by omega
      have : (M : ℝ) ≤ ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast hle
      exact this.trans (le_abs_self _)
    have hz2 : (M : ℝ) ≤ |(-(M : ℤ) : ℝ)| := by
      push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
    have hz3 : (M : ℝ) ≤ |((M : ℤ) : ℝ)| := by
      push_cast; exact le_abs_self _
    have hnorm3 : ‖S M - T (M / 2)‖ ≤ 3 * ((M : ℝ) - |t|)⁻¹ := by
      rw [hsub_eq]
      split_ifs
      · calc
          ‖(1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ))‖ ≤ ((M : ℝ) - |t|)⁻¹ :=
            hinv_le _ hz1
          _ ≤ 3 * ((M : ℝ) - |t|)⁻¹ := by
            have := inv_nonneg.mpr hM_sub_pos.le
            linarith
      · have hb1 := hinv_le _ hz1
        have hb2 := hterm_le (-(M : ℤ)) (-(M : ℤ)) (by rw [Int.cast_neg]; exact hz2)
        rw [Int.cast_neg] at hb2
        have hb3 := hterm_le (M : ℤ) (M : ℤ) hz3
        calc
          ‖(1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) +
              (-1 : ℂ) ^ (-(M : ℤ)) / ((t : ℂ) + (-(M : ℤ) : ℂ)) +
              (-1 : ℂ) ^ (M : ℤ) / ((t : ℂ) + ((M : ℤ) : ℂ))‖
              ≤ ‖(1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ)) +
                  (-1 : ℂ) ^ (-(M : ℤ)) / ((t : ℂ) + (-(M : ℤ) : ℂ))‖ +
                ‖(-1 : ℂ) ^ (M : ℤ) / ((t : ℂ) + ((M : ℤ) : ℂ))‖ := norm_add_le _ _
          _ ≤ (‖(1 : ℂ) / ((t : ℂ) + ((2 * ((M / 2 : ℕ) : ℤ) + 1 : ℤ) : ℂ))‖ +
                  ‖(-1 : ℂ) ^ (-(M : ℤ)) / ((t : ℂ) + (-(M : ℤ) : ℂ))‖) +
                ‖(-1 : ℂ) ^ (M : ℤ) / ((t : ℂ) + ((M : ℤ) : ℂ))‖ :=
                by exact add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((M : ℝ) - |t|)⁻¹ + ((M : ℝ) - |t|)⁻¹ + ((M : ℝ) - |t|)⁻¹ :=
                by exact add_le_add (add_le_add hb1 hb2) hb3
          _ = 3 * ((M : ℝ) - |t|)⁻¹ := by ring
    have hlt3 : 3 * ((M : ℝ) - |t|)⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hM_sub_pos]
      have : 3 / ε < (M : ℝ) - |t| := by linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp this
    exact hnorm3.trans_lt hlt3
  have hhalf_tendsto : Filter.Tendsto (fun M : ℕ => M / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun M hM => Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)⟩
  have hmain := (hT_tendsto.comp hhalf_tendsto).add hdiff_bound
  simp only [add_zero] at hmain
  refine hmain.congr fun M => ?_
  dsimp [S]
  ring

noncomputable def periodizedHilbertKernel (K : ℕ) (x : ℝ) : ℂ :=
  ((2*K+1:ℕ):ℂ)⁻¹ * ∑m∈Finset.Icc (-(K:ℤ)) (K:ℤ),∑n∈Finset.Icc (-(K:ℤ)) (K:ℤ),
    (-1:ℂ)^(m-n)/((x:ℂ)+((m-n:ℤ):ℂ))

 

theorem tendsto_periodizedHilbertKernel {x : ℝ} (hx : ∀k : ℤ, x≠(k:ℝ)) :
    Filter.Tendsto (fun K => periodizedHilbertKernel K x) Filter.atTop
      (𝓝 ((Real.pi/Real.sin (Real.pi*x):ℝ):ℂ)) := by
  apply (cesaro_tendsto_complex (tendsto_sum_neg_one_pow_div hx)).congr
  intro K
  unfold periodizedHilbertKernel
  congr 1
  exact (sum_Icc_sub_eq_cesaro (fun m => (-1:ℂ)^m/((x:ℂ)+(m:ℂ))) K).symm

 

theorem periodizedHilbertKernel_zero (K : ℕ) : periodizedHilbertKernel K 0=0 := by
  let S := Finset.Icc (-(K:ℤ)) (K:ℤ)
  let f (m n : ℤ) := (-1:ℂ)^(m-n)/((m-n:ℤ):ℂ)
  have hf (m n : ℤ) : f n m= -f m n := by
    dsimp only [f]
    rw [←neg_sub m n,zpow_neg_one_pow_neg,Int.cast_neg,div_neg]
  have H : ∑m∈S,∑n∈S,f m n = -(∑m∈S,∑n∈S,f m n) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => hf n m
  have hz : ∑m∈S,∑n∈S,f m n=0 := by linear_combination (norm := ring_nf) H/2
  simpa [periodizedHilbertKernel,S,f] using congrArg (((2*K+1:ℕ):ℂ)⁻¹*·) hz

 


end AnalyticNumberTheory.SieveMethods
