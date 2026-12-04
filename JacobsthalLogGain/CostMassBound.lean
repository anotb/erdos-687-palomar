/- SPDX-License-Identifier: Apache-2.0 -/
module

/-
The pointwise comparisons `oddCost_le_sub` and `evenCost_le_sub` follow `oddCost_le_major` and
`evenCost_le_major` in OpenAI's OnePairCost.lean at commit
fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb (Apache 2.0).
-/
public import OAI.NumberTheory.Jacobsthal.Estimates.OnePairCost
public import JacobsthalLogGain.EulerGammaBound

@[expose] public section

/-! An upper bound for the cost mass `M_g`. The proof of `costMass_le` bounds
    `log (1 + 1/s)` by `1/s` everywhere. Here the exact deficit is kept where the
    densities are explicit: `phiOdd = A` on `[1,3]` and `phiEven = A ψ` on `[2,4]`,
    with `A = 2 e^γ` and `ψ(s) = s/(s-1) - log (s-1)`. -/
namespace LogGain.CostBound
open Set MeasureTheory
open OAI.Erdos970
open NumberTheoryLean NumberTheoryLean.BuchstabBridge NumberTheoryLean.DerivativeWeights
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.NormalizedDeficits
open Erdos970Dependency.InvariantDensities Erdos970Dependency.DeficitIntegralValues
open Erdos970Dependency.InvariantCostBound

/-- `d(s) = 1/s - log (1 + 1/s)`. -/
noncomputable def dfun (s : ℝ) : ℝ := 1/s - cost s

theorem dfun_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : dfun t ≤ dfun s := by
  have ht : 0 < t := hs.trans_le hst
  unfold dfun cost
  have hx : 0 < 1 + 1/s := by positivity
  have hy : 0 < 1 + 1/t := by positivity
  have hle : 1/t ≤ 1/s := one_div_le_one_div_of_le hs hst
  have hlog : Real.log (1 + 1/s) - Real.log (1 + 1/t) ≤ (1 + 1/s)/(1 + 1/t) - 1 := by
    rw [← Real.log_div hx.ne' hy.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hfrac : (1 + 1/s)/(1 + 1/t) - 1 ≤ 1/s - 1/t := by
    rw [div_sub_one hy.ne', div_le_iff₀ hy]
    have h0 : 0 ≤ 1/s - 1/t := by linarith
    have h1 : 0 ≤ 1/t := by positivity
    nlinarith
  linarith

/-! ### The odd side on `[1,3]` -/

noncomputable def oddGain (s : ℝ) : ℝ := sieveA * (1/s - (1 - 1/s^2) * cost s)
noncomputable def oddSave : ℝ → ℝ := (Icc (1:ℝ) 3).indicator oddGain

theorem oddCost_le_sub (s : ℝ) : oddCost s ≤ oddMajor s - oddSave s := by
  by_cases hs : s ∈ Icc (1:ℝ) 3
  · have hs1 : (1:ℝ) ≤ s := hs.1
    have hs0 : 0 < s := by linarith
    have hphi := phiOdd_eq_deficits hs1
    rw [phiOdd_initial hs.2] at hphi
    have hmaj : upperDeficit s + lowerDeficit (s-1) = sieveA / s := by
      rw [eq_div_iff hs0.ne']
      linarith
    rw [oddSave, indicator_of_mem hs, oddCost, oddDensity, oddMajor,
      indicator_of_mem (show s ∈ Ici (1:ℝ) from hs1),
      indicator_of_mem (show s ∈ Ici (1:ℝ) from hs1)]
    try dsimp only
    rw [hmaj, phiOdd_initial hs.2, oddGain, oddFactor]
    apply le_of_eq
    field_simp
    ring
  · rw [oddSave, indicator_of_notMem hs, sub_zero]
    exact oddCost_le_major s

/-- A primitive of `1/s - (1 - 1/s^2) log(1+1/s)` on `(0,∞)`. -/
noncomputable def oddPrim (s : ℝ) : ℝ := 1/s - (s+1)^2/s * (Real.log (s+1) - Real.log s)

theorem cost_eq_log_sub {s : ℝ} (hs : 0 < s) : cost s = Real.log (s+1) - Real.log s := by
  unfold cost
  rw [← Real.log_div (by linarith) hs.ne']
  congr 1
  field_simp

theorem oddPrim_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt oddPrim (1/s - (1 - 1/s^2) * cost s) s := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have h1 := (hasDerivAt_const s (1:ℝ)).div (hasDerivAt_id s) hs.ne'
  have hn := ((hasDerivAt_id s).add (hasDerivAt_const s (1:ℝ))).pow 2
  have hq := hn.div (hasDerivAt_id s) hs.ne'
  have ha := ((hasDerivAt_id s).add (hasDerivAt_const s (1:ℝ))).log
    (ne_of_gt (by simp; linarith))
  have hb := Real.hasDerivAt_log hs.ne'
  have hd := h1.sub (hq.mul (ha.sub hb))
  refine hd.congr_deriv ?_
  rw [cost_eq_log_sub hs]
  simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  field_simp
  ring

theorem oddGain_integral :
    (∫ s in (1:ℝ)..3, oddGain s) = sieveA * (oddPrim 3 - oddPrim 1) := by
  unfold oddGain
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := oddPrim)]
  · intro s hs
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)] at hs
    exact oddPrim_deriv (by linarith [hs.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hs2 : s^2 ≠ 0 := pow_ne_zero 2 hs0
    have hs1 : 1 + 1/s ≠ 0 := by
      have : 0 < 1/s := by apply one_div_pos.mpr; linarith [hs.1]
      linarith
    apply ContinuousAt.continuousWithinAt
    unfold cost
    fun_prop (disch := assumption)

theorem oddPrim_values :
    oddPrim 3 - oddPrim 1 = (16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3 := by
  unfold oddPrim
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  norm_num [h4, Real.log_one]
  ring

theorem oddSave_integrable : Integrable oddSave := by
  unfold oddSave
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro s hs
  have hs0 : s ≠ 0 := by linarith [hs.1]
  have hs2 : s^2 ≠ 0 := pow_ne_zero 2 hs0
  have hs1 : 1 + 1/s ≠ 0 := by
    have : 0 < 1/s := by apply one_div_pos.mpr; linarith [hs.1]
    linarith
  apply ContinuousAt.continuousWithinAt
  unfold oddGain cost
  fun_prop (disch := assumption)

theorem oddSave_integral :
    (∫ s, oddSave s) = sieveA * ((16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3) := by
  unfold oddSave
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 3), oddGain_integral, oddPrim_values]

theorem odd_cost_le :
    (∫ s, oddCost s) ≤ sieveA + 1 - sieveA * ((16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3) := by
  have hm : Integrable (fun s => oddMajor s - oddSave s) := oddMajor_integrable.sub oddSave_integrable
  have h := integral_mono oddCost_integrable hm oddCost_le_sub
  rw [integral_sub oddMajor_integrable oddSave_integrable, oddSave_integral, oddMajor,
    integral_indicator measurableSet_Ici, odd_majorant_integral.2] at h
  exact h

/-! ### The even side on `[2,4]` -/

/-- A primitive of `ψ(s) = s/(s-1) - log (s-1)` on `(1,∞)`. -/
noncomputable def evenPrim (s : ℝ) : ℝ := 2*s - 1 + (2-s)*Real.log (s-1)

theorem evenPrim_deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt evenPrim (s/(s-1) - Real.log (s-1)) s := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have ha := ((hasDerivAt_const s (2:ℝ)).mul (hasDerivAt_id s)).sub (hasDerivAt_const s (1:ℝ))
  have hb := (hasDerivAt_const s (2:ℝ)).sub (hasDerivAt_id s)
  have hc := ((hasDerivAt_id s).sub (hasDerivAt_const s (1:ℝ))).log
    (by simpa using hs1)
  have hd := ha.add (hb.mul hc)
  refine hd.congr_deriv ?_
  simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  field_simp
  ring

theorem evenInitial_integral {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (∫ s in p..q, evenInitial s) = sieveA * (evenPrim q - evenPrim p) := by
  unfold evenInitial
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := evenPrim)]
  · intro s hs
    rw [uIcc_of_le hpq] at hs
    exact evenPrim_deriv (by linarith [hs.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    intro s hs
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)

noncomputable def evenSave (s : ℝ) : ℝ :=
  (Icc (2:ℝ) 3).indicator (fun s => evenInitial s * dfun 3) s +
    (Ioc (3:ℝ) 4).indicator (fun s => evenInitial s * dfun 4) s

theorem evenCost_le_sub (s : ℝ) : evenCost s ≤ evenMajor s - evenSave s := by
  by_cases hs : s ∈ Icc (2:ℝ) 4
  · have hs2 : (2:ℝ) ≤ s := hs.1
    have hs0 : 0 < s := by linarith
    have hphi := phiEven_eq_deficits hs2
    have hpos := phiEven_pos (by linarith : (1:ℝ) < s)
    have hexp := phiEven_explicit (by linarith : (1:ℝ) < s) hs.2
    have hmaj : lowerDeficit s + upperDeficit (s-1) = phiEven s / s := by
      rw [eq_div_iff hs0.ne']
      linarith
    have hbase : evenMajor s - evenCost s = phiEven s * dfun s := by
      rw [evenCost, evenDensity, evenMajor, indicator_of_mem (show s ∈ Ici (2:ℝ) from hs2),
        indicator_of_mem (show s ∈ Ici (2:ℝ) from hs2)]
      try dsimp only
      rw [hmaj, dfun]
      ring
    have hsave : evenSave s ≤ phiEven s * dfun s := by
      unfold evenSave
      by_cases h3 : s ≤ 3
      · rw [indicator_of_mem (show s ∈ Icc (2:ℝ) 3 from ⟨hs2, h3⟩),
          indicator_of_notMem (show s ∉ Ioc (3:ℝ) 4 from fun h => by linarith [h.1]), add_zero,
          ← hexp]
        exact mul_le_mul_of_nonneg_left (dfun_anti hs0 h3) hpos.le
      · push Not at h3
        rw [indicator_of_notMem (show s ∉ Icc (2:ℝ) 3 from fun h => by linarith [h.2]),
          indicator_of_mem (show s ∈ Ioc (3:ℝ) 4 from ⟨h3, hs.2⟩), zero_add, ← hexp]
        exact mul_le_mul_of_nonneg_left (dfun_anti hs0 hs.2) hpos.le
    linarith
  · have hz : evenSave s = 0 := by
      unfold evenSave
      rw [indicator_of_notMem (show s ∉ Icc (2:ℝ) 3 from fun h => hs ⟨h.1, by linarith [h.2]⟩),
        indicator_of_notMem (show s ∉ Ioc (3:ℝ) 4 from fun h => hs ⟨by linarith [h.1], h.2⟩),
        add_zero]
    rw [hz, sub_zero]
    exact evenCost_le_major s

theorem evenInitial_continuousOn {p q : ℝ} (hp : 1 < p) : ContinuousOn evenInitial (Icc p q) := by
  intro s hs
  have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
  apply ContinuousAt.continuousWithinAt
  unfold evenInitial
  fun_prop (disch := assumption)

theorem evenSave_integrable : Integrable evenSave := by
  have h3 : Integrable ((Icc (2:ℝ) 3).indicator (fun s => evenInitial s * dfun 3)) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact ((evenInitial_continuousOn (by norm_num)).mul continuousOn_const).integrableOn_compact
      isCompact_Icc
  have h4 : Integrable ((Ioc (3:ℝ) 4).indicator (fun s => evenInitial s * dfun 4)) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact (((evenInitial_continuousOn (q := 4) (by norm_num)).mul continuousOn_const).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact h3.add h4

theorem evenSave_integral :
    (∫ s, evenSave s) = sieveA * (dfun 3 * (evenPrim 3 - evenPrim 2) +
      dfun 4 * (evenPrim 4 - evenPrim 3)) := by
  have h3 : Integrable ((Icc (2:ℝ) 3).indicator (fun s => evenInitial s * dfun 3)) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact ((evenInitial_continuousOn (by norm_num)).mul continuousOn_const).integrableOn_compact
      isCompact_Icc
  have h4 : Integrable ((Ioc (3:ℝ) 4).indicator (fun s => evenInitial s * dfun 4)) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact (((evenInitial_continuousOn (q := 4) (by norm_num)).mul continuousOn_const).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  unfold evenSave
  rw [integral_add h3 h4, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (2:ℝ) ≤ 3),
    ← intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 4),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    evenInitial_integral (p := 2) (q := 3) (by norm_num) (by norm_num),
    evenInitial_integral (p := 3) (q := 4) (by norm_num) (by norm_num)]
  ring

theorem even_cost_le :
    (∫ s, evenCost s) ≤ sieveA - 1 - sieveA * (dfun 3 * (evenPrim 3 - evenPrim 2) +
      dfun 4 * (evenPrim 4 - evenPrim 3)) := by
  have hm : Integrable (fun s => evenMajor s - evenSave s) :=
    evenMajor_integrable.sub evenSave_integrable
  have h := integral_mono evenCost_integrable hm evenCost_le_sub
  rw [integral_sub evenMajor_integrable evenSave_integrable, evenSave_integral, evenMajor,
    integral_indicator measurableSet_Ici, even_majorant_integral.2] at h
  exact h

/-! ### Numerical bound -/

theorem costMass_le_explicit :
    costMass ≤ sieveA * (2 - ((16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3)
      - (dfun 3 * (evenPrim 3 - evenPrim 2) + dfun 4 * (evenPrim 4 - evenPrim 3))) := by
  unfold costMass
  have he := even_cost_le
  have ho := odd_cost_le
  nlinarith

theorem costMass_lt : costMass < (4853:ℝ)/1000 := by
  have hc := costMass_le_explicit
  have hA : sieveA < (358:ℝ)/100 := by
    unfold sieveA
    linarith [LogGain.EulerBound.exp_gamma_lt]
  have hA0 : 0 < sieveA := sieveA_pos
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  have hd3 : dfun 3 = 1/3 - (2*Real.log 2 - Real.log 3) := by
    unfold dfun cost
    rw [show (1:ℝ) + 1/3 = 2^2/3 by norm_num,
      Real.log_div (by norm_num : (2:ℝ)^2 ≠ 0) (by norm_num : (3:ℝ) ≠ 0), Real.log_pow]
    norm_num
  have hd4 : dfun 4 = 1/4 - (Real.log 5 - 2*Real.log 2) := by
    unfold dfun cost
    rw [show (1:ℝ) + 1/4 = 5/2^2 by norm_num,
      Real.log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (2:ℝ)^2 ≠ 0), Real.log_pow]
    norm_num
  have he2 : evenPrim 3 - evenPrim 2 = 2 - Real.log 2 := by
    unfold evenPrim
    norm_num [Real.log_one]
    ring
  have he3 : evenPrim 4 - evenPrim 3 = 2 - 2*Real.log 3 + Real.log 2 := by
    unfold evenPrim
    norm_num
    ring
  rw [hd3, hd4, he2, he3] at hc
  norm_num at h2l h2u h3l h3u h5l h5u
  -- each factor of the even saving is positive and bounded below
  have hd3l : (456/10000:ℝ) < 1/3 - (2*Real.log 2 - Real.log 3) := by linarith
  have hd4l : (268/10000:ℝ) < 1/4 - (Real.log 5 - 2*Real.log 2) := by linarith
  have hp2 : (1306/1000:ℝ) < 2 - Real.log 2 := by linarith
  have hp3 : (495/1000:ℝ) < 2 - 2*Real.log 3 + Real.log 2 := by linarith
  have hk3 : (456/10000:ℝ)*(1306/1000) + (268/10000)*(495/1000) <
      (1/3 - (2*Real.log 2 - Real.log 3))*(2 - Real.log 2) +
        (1/4 - (Real.log 5 - 2*Real.log 2))*(2 - 2*Real.log 3 + Real.log 2) := by
    have := mul_lt_mul'' hd3l hp2 (by norm_num) (by norm_num)
    have := mul_lt_mul'' hd4l hp3 (by norm_num) (by norm_num)
    linarith
  have hk12 : (5716/10000:ℝ) < (16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3 := by linarith
  have hbr : 2 - ((16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3) -
      ((1/3 - (2*Real.log 2 - Real.log 3))*(2 - Real.log 2) +
        (1/4 - (Real.log 5 - 2*Real.log 2))*(2 - 2*Real.log 3 + Real.log 2)) <
      2 - 5716/10000 - ((456/10000)*(1306/1000) + (268/10000)*(495/1000)) := by linarith
  have hbr0 : 0 < 2 - (5716:ℝ)/10000 - ((456/10000)*(1306/1000) + (268/10000)*(495/1000)) := by
    norm_num
  calc costMass ≤ _ := hc
    _ ≤ sieveA * (2 - 5716/10000 - ((456/10000)*(1306/1000) + (268/10000)*(495/1000))) :=
        mul_le_mul_of_nonneg_left hbr.le hA0.le
    _ < (358/100) * (2 - 5716/10000 - ((456/10000)*(1306/1000) + (268/10000)*(495/1000))) :=
        mul_lt_mul_of_pos_right hA hbr0
    _ < _ := by norm_num

end LogGain.CostBound
