/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.CoreCoordinates
public import OAI.NumberTheory.Jacobsthal.Sieve.ClosedEulerIndividualUpper

@[expose] public section

namespace LogGain.Source
open Set Filter OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open scoped Topology

private theorem logwidth_ratio :
    Tendsto (fun z : ℝ => Real.log (width z) / Real.log (Real.log z)) atTop (𝓝 1) := by
  have h0 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hh : Tendsto (fun L : ℝ => 1-2*(Real.log (Real.log L)/Real.log L)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L : ℝ => Real.log (Real.log L)/Real.log L) atTop (𝓝 0) := by
      simpa only [Function.comp_def,id_eq] using! h0.comp Real.tendsto_log_atTop
    simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (h1.const_mul 2)
  apply (hh.comp Real.tendsto_log_atTop).congr'
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with z h
  have hL : Real.log z ≠ 0 := by linarith
  have hll : Real.log (Real.log z) ≠ 0 := (Real.log_pos h).ne'
  dsimp only [Function.comp_def]
  rw [width, Real.log_div hL (pow_ne_zero 2 hll), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  field_simp

private theorem near_euler (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    ∀ᶠ w : ℝ in atTop,
      s*Real.exp (-Real.eulerMascheroniConstant) / Real.log w ≤ SmallSieveFinite.smallEuler ⌊w⌋₊ := by
  have hnorm := (tendsto_order.mp ReferenceMertens.normalization_tendsto_one).2
    (1/s) ((lt_div_iff₀ hs).mpr (by simpa using hs1))
  filter_upwards [hnorm,ErdosInverseEuler.smallEuler_log_bounds] with w h hpos
  have hw : 0 < Real.log w := Real.log_pos (by linarith [hpos.1])
  have hv := hpos.2.1
  have h' : Real.exp (-Real.eulerMascheroniConstant) /
      (Real.log w * SmallSieveFinite.smallEuler ⌊w⌋₊) ≤ 1/s := by
    simpa only [ReferenceMertens.normalization, ← ErdosInverseEuler.smallEuler_eq_primeProduct]
      using h.le
  have hh := (div_le_div_iff₀ (mul_pos hw hv) hs).mp h'
  apply (div_le_iff₀ hw).mpr
  linarith only [hh]

/-- A raw root coefficient of exp(γ) times A loses at most the two
    independently adjustable factors s in its conversion. -/
theorem core_from_raw {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (hs1 : s < 1)
    (hcount : ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      (Real.exp Real.eulerMascheroniConstant*A) *
        ((lengthAt z : ℝ)*SmallSieveFinite.smallEuler ⌊width z⌋₊ / (depth z)^2) ≤
      ((LogGain.survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ)) :
    ∀ᶠ z : ℝ in atTop, ∀ a : ℕ → ℕ,
      (A*s^2)*Real.log (Real.log z)*((lengthAt z : ℝ)/(Real.log z)^2) ≤
      ((LogGain.survivors ⌊z⌋₊ (lengthAt z) a).card : ℝ) := by
  have hwidth : Tendsto width atTop atTop := by
    exact width_tendsto
  have hr := logwidth_ratio.eventually (Ioi_mem_nhds hs1)
  filter_upwards [hcount, hwidth.eventually (near_euler s hs hs1),hr,
      hwidth.eventually (eventually_gt_atTop (1:ℝ)),
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with z hc he hR hw hZ
  have hz : 0 < Real.log z := by linarith
  have hll : 0 < Real.log (Real.log z) := Real.log_pos hZ
  have hlw : 0 < Real.log (width z) := Real.log_pos hw
  have hr' : s * Real.log (Real.log z) ≤ Real.log (width z) :=
    ((lt_div_iff₀ hll).mp hR).le
  intro a
  apply le_trans _ (hc a)
  calc
    (A*s^2)*Real.log (Real.log z)*((lengthAt z : ℝ)/(Real.log z)^2)
      = (s*Real.log (Real.log z))*(A*s*((lengthAt z : ℝ)/(Real.log z)^2)) := by ring
    _ ≤ Real.log (width z)*(A*s*((lengthAt z : ℝ)/(Real.log z)^2)) :=
      mul_le_mul_of_nonneg_right hr' (by positivity)
    _ = (Real.exp Real.eulerMascheroniConstant*A)*
        ((lengthAt z : ℝ)*(s*Real.exp (-Real.eulerMascheroniConstant)/Real.log (width z))/(depth z)^2) := by
      rw [Real.exp_neg]
      unfold depth
      field_simp [hlw.ne',hz.ne']
    _ ≤ _ := by gcongr

end LogGain.Source
