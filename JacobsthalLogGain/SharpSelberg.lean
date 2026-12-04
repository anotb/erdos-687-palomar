/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.Progression
public import PrimeNumberTheoremAnd.BrunTitchmarsh
public import OAI.NumberTheory.Jacobsthal.Sieve.IntervalBoundingSieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter Real
open OAI.Erdos970.NumberTheoryLean
namespace LogGain.ProgressionBridge

/-- Every residue assignment can be translated to a positive interval missing
    the ordinary zero residues, so the published Selberg estimate applies. -/
theorem shortBoard_selberg (T z : ℕ) (a : ℕ → ℕ) (D : ℝ)
    (hT : 0 < T) (hD : 1 < D) (hDz : D ≤ z) :
    ((shortBoard T z a).card : ℝ) ≤ 2*T/log D + 5*D*(1+log D)^3 := by
  classical
  let P := IntervalBoundingSieve.cutoffProduct z
  have hP : 0 < P := Nat.pos_iff_ne_zero.mpr (IntervalBoundingSieve.cutoffProduct_squarefree z).ne_zero
  obtain ⟨A, hA⟩ := IntervalBoundingSieve.exists_residue_translation P a
  let B := A+P
  have hB : (0 : ℝ) < B := by exact_mod_cast (by dsimp [B]; omega : 0 < B)
  have hproof := BrunTitchmarsh.siftedSum_le (B:ℝ) T D hB (Nat.cast_pos.mpr hT) hD
  rw [BrunTitchmarsh.siftedSum_eq_card] at hproof
  let S := (Finset.Icc B (B+T)).filter (fun d : ℕ => ∀ p : ℕ, p.Prime → (p:ℝ) ≤ D → ¬ p ∣ d)
  have hSb : (S.card : ℝ) ≤ 2*T/log D + 5*D*(1+log D)^3 := by
    simpa only [S, ← Nat.cast_add, Nat.ceil_natCast, Nat.floor_natCast] using hproof
  have hcard : (shortBoard T z a).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => B+j)
    · intro j hj
      obtain ⟨hjT, havoids⟩ := mem_shortBoard.mp hj
      change B+j ∈ S
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_,?_⟩,?_⟩
      · omega
      · omega
      · intro p hp hple hd
        have hpz : p ≤ z := Nat.cast_le.mp (hple.trans hDz)
        have hpP : p ∈ P.primeFactors := by
          dsimp [P]
          rw [IntervalBoundingSieve.cutoffProduct_primeFactors]
          exact LargePrimeDeletion.mem_cutoffPrimes.mpr ⟨hp,hpz⟩
        have he : B+j = (A+j)+P := by dsimp [B]; omega
        change p ∣ B+j at hd
        rw [he] at hd
        exact havoids p (by simp; omega) hp ((hA p hpP j).mp
          ((Nat.dvd_add_iff_left (Nat.dvd_of_mem_primeFactors hpP)).mpr hd))
    · intro j hj k hk h
      exact Nat.add_left_cancel h
  exact (by exact_mod_cast hcard : ((shortBoard T z a).card : ℝ) ≤ S.card).trans hSb


-- Fix the Selberg level at T^(99/100). The polynomial remainder is little-o
-- of T/log T and the coefficient of the main term is 200/99.
theorem eventually_shortBoard_205 :
    ∀ᶠ T : ℕ in atTop, ∀ (z : ℕ) (a : ℕ → ℕ), T ≤ z →
      ((shortBoard T z a).card : ℝ) ≤ (41/20:ℝ)*T / log T := by
  let b : ℝ := 99/100
  have hb : 0 < b := by norm_num [b]
  have hb1 : b ≤ 1 := by norm_num [b]
  have hsmall := (isLittleO_log_rpow_rpow_atTop 4 (show 0 < 1-b by norm_num [b])).bound
      (show (0:ℝ) < 1/4000 by norm_num)
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, hlog.eventually_ge_atTop 1,
      eventually_ge_atTop (2:ℕ)] with T hsmall hlog hT
  intro z a hTz
  let t := (T:ℝ)
  let L := log t
  have ht : 1 < t := by dsimp [t]; exact_mod_cast (by omega : 1 < T)
  have htpos := zero_lt_one.trans ht
  change 1 ≤ L at hlog
  have hLpos : 0 < L := by linarith
  let D := t^b
  have hD : 1 < D := Real.one_lt_rpow ht hb
  have hDz : D ≤ z := (Real.rpow_le_rpow_of_exponent_le ht.le hb1).trans
    (by simpa [t] using (by exact_mod_cast hTz : (T:ℝ) ≤ z))
  have h := shortBoard_selberg T z a D (by omega) hD hDz
  have hlogD : log D = b*L := Real.log_rpow htpos _
  change ‖log t ^ (4:ℝ)‖ ≤ _ * ‖t ^ (1-b)‖ at hsmall
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsmall
  change L^4 ≤ _ * (t ^ (1-b)) at hsmall
  have hD0 := hD.le.trans' zero_le_one
  have hcancel : D*t^(1-b) = t := by
    dsimp [D]
    rw [← Real.rpow_add htpos, show b+(1-b)=1 by ring, Real.rpow_one]
  have hcoef : 1+log D ≤ 2*L := by
    rw [hlogD]
    nlinarith [mul_le_mul_of_nonneg_right hb1 hLpos.le]
  have hcube : (1+log D)^3 ≤ (2*L)^3 :=
    pow_le_pow_left₀ (by have := Real.log_pos hD; linarith) hcoef 3
  have herr : 5*D*(1+log D)^3 ≤ (1/100:ℝ)*t/L := by
    apply (le_div_iff₀ hLpos).mpr
    calc
      _ ≤ (5*D*(2*L)^3)*L := by gcongr
      _ = D*(40*L^4) := by ring
      _ ≤ D*((1/100:ℝ)*t^(1-b)) := by
        apply mul_le_mul_of_nonneg_left _ hD0
        linarith
      _ = _ := by rw [← mul_assoc, mul_comm D (1/100:ℝ), mul_assoc, hcancel]
  have hmain : 2*t/log D = (200/99:ℝ)*t/L := by
    rw [hlogD]
    dsimp [b]
    ring
  change ((shortBoard T z a).card : ℝ) ≤ (41/20:ℝ)*t/L
  change ((shortBoard T z a).card : ℝ) ≤ 2*t/log D+5*D*(1+log D)^3 at h
  rw [hmain] at h
  have := h.trans (add_le_add_right herr _)
  apply this.trans
  rw [← add_div, ← add_mul]
  apply div_le_div_of_nonneg_right _ hLpos.le
  apply mul_le_mul_of_nonneg_right _ htpos.le
  norm_num

end LogGain.ProgressionBridge


