/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.LogGain
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Conversion of the survivor count with the source's Euler-product
    normalization to the hypothesis of the logarithmic-gain argument. -/
namespace LogGain.Source

open Filter Asymptotics

noncomputable def width (z : ℝ) : ℝ := Real.log z / (Real.log (Real.log z))^2
noncomputable def depth (z : ℝ) : ℝ := Real.log z / Real.log (width z)

def CountEstimate (euler : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
    c * ((lengthAt z : ℝ) * euler ⌊width z⌋₊ / (depth z)^2) ≤
      ((survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ)

def EulerEstimate (euler : ℕ → ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ w : ℝ in atTop, d / Real.log w ≤ euler ⌊w⌋₊

private theorem eventually_sqrt_le_width :
    ∀ᶠ z : ℝ in atTop, Real.sqrt (Real.log z) ≤ width z := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1/2) (by norm_num)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [Real.tendsto_log_atTop.eventually h,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with z h hl
  have hs : (Real.log (Real.log z))^2 ≤ Real.sqrt (Real.log z) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
    norm_num only [Nat.cast_ofNat] at h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (Real.log z))),
      one_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg (Real.log z))] using h
  apply (le_div_iff₀ (sq_pos_of_pos (Real.log_pos hl))).mpr
  have hh := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (Real.log z))
  simpa only [Real.mul_self_sqrt (by linarith : 0 ≤ Real.log z)] using hh

theorem width_tendsto : Tendsto width atTop atTop := by
  apply tendsto_atTop.mpr
  intro y
  have h := (tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).comp Real.tendsto_log_atTop
  filter_upwards [eventually_sqrt_le_width,
    h.eventually (eventually_ge_atTop y)]
    with z hw hs
  exact (show y ≤ Real.sqrt (Real.log z) by simpa [Function.comp_def, Real.sqrt_eq_rpow] using hs).trans hw

theorem normalized_core_at {euler : ℕ → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hcount : ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      c * ((lengthAt z : ℝ) * euler ⌊width z⌋₊ / (depth z)^2) ≤
        ((survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ))
    (hprod : ∀ᶠ w : ℝ in atTop, d / Real.log w ≤ euler ⌊w⌋₊) :
    ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      (c*d/2) * Real.log (Real.log z) * ((lengthAt z : ℝ) / (Real.log z)^2) ≤
        ((survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ) := by
  filter_upwards [hcount, width_tendsto.eventually hprod, eventually_sqrt_le_width,
    width_tendsto.eventually (eventually_gt_atTop (1:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with z hcnt hV hs hw hl
  have hlog : 0 < Real.log (width z) := Real.log_pos hw
  have hlogz : 0 < Real.log z := by linarith
  have hL : Real.log (Real.log z) / 2 ≤ Real.log (width z) := by
    simpa only [Real.log_sqrt (le_of_lt hlogz)] using
      Real.log_le_log (Real.sqrt_pos.2 hlogz) hs
  intro a
  apply le_trans _ (hcnt a)
  calc
    c*d/2 * Real.log (Real.log z) * ((lengthAt z : ℝ) / (Real.log z)^2)
      = (Real.log (Real.log z)/2) * (c*d*((lengthAt z : ℝ)/(Real.log z)^2)) := by ring
    _ ≤ Real.log (width z) * (c*d*((lengthAt z : ℝ)/(Real.log z)^2)) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = c * ((lengthAt z : ℝ) * (d/Real.log (width z)) / (depth z)^2) := by
      unfold depth
      field_simp [hlog.ne',hlogz.ne']
    _ ≤ c * ((lengthAt z : ℝ) * euler ⌊width z⌋₊ / (depth z)^2) := by
      gcongr

theorem core_of_normalized_count {euler : ℕ → ℝ}
    (hc : CountEstimate euler) (he : EulerEstimate euler) : CoreEstimate := by
  obtain ⟨c,hc,hcount⟩ := hc
  obtain ⟨d,hd,hprod⟩ := he
  exact ⟨c*d/2, by positivity, normalized_core_at hc hd hcount hprod⟩


end LogGain.Source
