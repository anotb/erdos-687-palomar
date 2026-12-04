/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section

/-! Euler's constant is at most `H_n - log (n + 1/2)` for every `n`; with `n = 4`
    this gives `exp γ < 179/100`. -/
namespace LogGain.EulerBound
open Filter Real
open scoped Topology

/-- The first term of the series for `log ((a+1)/a)` at `a = n + 1/2`. -/
theorem inv_succ_le_log_ratio (n : ℕ) :
    1/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+3/2) - Real.log ((n:ℝ)+1/2) := by
  have ha : (0:ℝ) < (n:ℝ)+1/2 := by positivity
  have h := Real.hasSum_log_one_add_inv ha
  have hle := le_hasSum h 0 (fun k _ => by positivity)
  have hrw : 1 + ((n:ℝ)+1/2)⁻¹ = ((n:ℝ)+3/2)/((n:ℝ)+1/2) := by
    field_simp
    ring
  rw [hrw, Real.log_div (by positivity) (by positivity)] at hle
  refine le_trans (le_of_eq ?_) hle
  push_cast
  field_simp
  ring

/-- `H_n - log (n + 1/2)`. -/
noncomputable def shifted (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log ((n:ℝ)+1/2)

theorem shifted_antitone : Antitone shifted := by
  apply antitone_nat_of_succ_le
  intro n
  have h := inv_succ_le_log_ratio n
  unfold shifted
  rw [harmonic_succ]
  push_cast
  rw [show (n:ℝ)+1+1/2 = (n:ℝ)+3/2 by ring]
  have he : ((n:ℝ)+1)⁻¹ = 1/((n:ℝ)+1) := by rw [one_div]
  rw [he]
  linarith

theorem gamma_le_shifted (n : ℕ) : eulerMascheroniConstant ≤ shifted n := by
  have hlim := Real.tendsto_harmonic_sub_log
  have hzero : Tendsto (fun N : ℕ => (1/2:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)
  have hrhs : Tendsto (fun N : ℕ => shifted n + (1/2:ℝ)/(N:ℝ)) atTop (𝓝 (shifted n)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hzero
  apply le_of_tendsto_of_tendsto hlim hrhs
  filter_upwards [eventually_ge_atTop (max n 1)] with N hN
  have hnN : n ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hmono := shifted_antitone hnN
  have hlog : Real.log ((N:ℝ)+1/2) - Real.log N ≤ (1/2:ℝ)/(N:ℝ) := by
    rw [← Real.log_div (by positivity) hNpos.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < ((N:ℝ)+1/2)/N by positivity)
    have he : ((N:ℝ)+1/2)/N - 1 = (1/2:ℝ)/N := by field_simp; ring
    linarith
  unfold shifted at hmono ⊢
  linarith

theorem harmonic_four : (harmonic 4 : ℝ) = 25/12 := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem exp_gamma_lt : Real.exp eulerMascheroniConstant < 179/100 := by
  have hg := gamma_le_shifted 4
  unfold shifted at hg
  rw [harmonic_four] at hg
  norm_num only [Nat.cast_ofNat] at hg
  have h8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have hsplit : Real.log (179/100) + Real.log (9/2) = 3*Real.log 2 + Real.log (1611/1600) := by
    rw [← h8, ← Real.log_mul (by norm_num : (179/100:ℝ) ≠ 0) (by norm_num : (9/2:ℝ) ≠ 0),
      ← Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (by norm_num : (1611/1600:ℝ) ≠ 0)]
    norm_num
  have hsmall : 1 - (1611/1600 : ℝ)⁻¹ ≤ Real.log (1611/1600) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h2 := Real.log_two_gt_d9
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 179/100)).mp
  norm_num at hsmall h2
  linarith

end LogGain.EulerBound
