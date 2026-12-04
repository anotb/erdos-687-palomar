/- SPDX-License-Identifier: Apache-2.0 -/
module

/-
The weighted terminal-block lemmas here adapt `scalarTailMass_zero_outer`,
`evenGate_weighted_swap` and `scalarTailMass_zero_triple` from OpenAI's
TerminalForceIntegral.lean at commit fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb
(Apache 2.0) from the weight `y^2` to `y^2 - e`, which keeps the even-side term.
-/
public import OAI.NumberTheory.Jacobsthal.Estimates.SourceRootReference
public import JacobsthalLogGain.LossFourClosed

@[expose] public section

/-! The fourth first-omission loss `omissionLossTerm 3` equals the iterated integral of
    `K4`, hence its closed form `L4closed`. -/
namespace LogGain.LossFour
open MeasureTheory Set
open OAI.Erdos970
open ErdosContinuousOmission ErdosContinuousBoundary ErdosOmissionBindings ErdosOmissionTail
open NumberTheoryLean.FinitePathGeometry

/-- The `(y^2 - e)`-weighted outer integrand of a terminal block. -/
noncomputable def outerE (e S : ℝ) (p : ℝ×ℝ) : ℝ :=
  if S/2+p.2 ≤ p.1 then
    2*(p.1^2-e)*gate omissionForce .even (2*p.1+2-S-p.2) p.2/(max 1 p.2) else 0

theorem outerE_measurable (e S : ℝ) : Measurable (outerE e S) := by
  have hc0 : Continuous (fun p : ℝ×ℝ => gate omissionForce .even p.1 p.2) :=
    gate_continuous omissionForce_continuous .even
  have hp : Continuous (fun p : ℝ×ℝ => (2*p.1+2-S-p.2,p.2)) := by fun_prop
  have hc : Continuous (fun p : ℝ×ℝ => gate omissionForce .even (2*p.1+2-S-p.2) p.2) :=
    hc0.comp hp
  exact Measurable.ite (measurableSet_le (measurable_const.add measurable_snd) measurable_fst)
    (((measurable_const.mul ((measurable_fst.pow_const 2).sub measurable_const)).mul
      hc.measurable).div (measurable_const.max measurable_snd)) measurable_const

theorem weight_abs_le {e y Y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ Y) : |y^2-e| ≤ Y^2+|e| := by
  have h1 : |y^2-e| ≤ |y^2|+|e| := abs_sub _ _
  have h2 : y^2 ≤ Y^2 := by nlinarith
  rw [abs_of_nonneg (sq_nonneg y)] at h1
  linarith

theorem outerE_bound (e S a : ℝ) {y Y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ Y) :
    |outerE e S (y,a)| ≤ 2*(Y^2+|e|) := by
  have hE : 0 ≤ 2*(Y^2+|e|) := by positivity
  unfold outerE
  split_ifs
  · have hp := gate_nonnegative omissionForce_nonnegative .even (2*y+2-S-a) a
    have hu := gateIterate_force_le_one 1 .even (2*y+2-S-a) a
    change gate omissionForce .even (2*y+2-S-a) a ≤ 1 at hu
    have hw := weight_abs_le (e := e) hy0 hyY
    have hm : (1:ℝ) ≤ max 1 a := le_max_left _ _
    have hmpos : (0:ℝ) < max 1 a := by linarith
    rw [abs_div, abs_of_pos hmpos, abs_mul, abs_mul, abs_of_nonneg hp, abs_two]
    calc 2 * |y^2-e| * gate omissionForce .even (2*y+2-S-a) a / max 1 a
        ≤ 2 * |y^2-e| * gate omissionForce .even (2*y+2-S-a) a :=
          div_le_self (by positivity) hm
      _ ≤ 2*(Y^2+|e|)*1 := by
          apply mul_le_mul (by linarith) hu hp (by positivity)
      _ = _ := mul_one _
  · simpa only [abs_zero] using hE

theorem weighted_outer (e : ℝ) {S b Y : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hY : S/2+4 ≤ Y) :
    (∫ y in Icc (1:ℝ) Y, 2*(y^2-e)*terminalBlock (2*y+2-S) b) =
      ∫ a : ℝ in 1..b, (2/a)*(∫ y : ℝ in S/2+a..Y,
        (y^2-e)*gate omissionForce .even (2*y+2-S-a) a) := by
  have hl (y : ℝ) : 2*(y^2-e)*terminalBlock (2*y+2-S) b =
      ∫ a in Icc (1:ℝ) b, outerE e S (y,a) := by
    rw [terminalBlock_mask S y hb1 hb2, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    dsimp only [outerE]
    split_ifs <;> ring
  have hs := bounded_rectangle_swap (outerE_measurable e S) 1 Y 1 b (2*(Y^2+|e|))
    (fun y hy a _ha => outerE_bound e S a (by linarith [hy.1]) hy.2)
  have hr (a : ℝ) (ha : a ∈ Icc (1:ℝ) b) :
      (∫ y in Icc (1:ℝ) Y, outerE e S (y,a)) =
        (2/a)*(∫ y : ℝ in S/2+a..Y, (y^2-e)*gate omissionForce .even (2*y+2-S-a) a) := by
    have ha2 : a ≤ 2 := ha.2.trans hb2
    have hlo : 1 ≤ S/2+a := by linarith [ha.1]
    have hhi : S/2+a ≤ Y := by linarith
    have hset : Icc (1:ℝ) Y ∩ Ici (S/2+a) = Icc (S/2+a) Y := by
      ext y
      constructor
      · rintro ⟨hy,hylo⟩
        exact ⟨hylo,hy.2⟩
      · intro hy
        exact ⟨⟨hlo.trans hy.1,hy.2⟩,hy.1⟩
    have he : (fun y : ℝ => outerE e S (y,a)) =
        (Ici (S/2+a)).indicator
          (fun y => (2/a)*((y^2-e)*gate omissionForce .even (2*y+2-S-a) a)) := by
      funext y
      unfold outerE
      by_cases h : S/2+a ≤ y
      · rw [ite_eq_left h, indicator_of_mem (show y ∈ Ici (S/2+a) from h), max_eq_right ha.1]
        ring
      · rw [ite_eq_right h, indicator_of_notMem (show y ∉ Ici (S/2+a) from h)]
    rw [he, setIntegral_indicator measurableSet_Ici, hset, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hhi]
  simp_rw [hl]
  rw [hs, intervalIntegral.integral_of_le hb1, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc hr

theorem evenGate_swapE (e S a l Y : ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hl : 0 ≤ l) (hlY : l ≤ Y) :
    (∫ y : ℝ in l..Y, (y^2-e)*gate omissionForce .even (2*y+2-S-a) a) =
      ∫ u : ℝ in 1..a, (∫ y : ℝ in l..Y, (y^2-e)*omissionForce .odd (2*y+2-S-a-u) u)/u := by
  let G : ℝ×ℝ → ℝ := fun p => (p.1^2-e)*omissionForce .odd (2*p.1+2-S-a-p.2) p.2/(max 1 p.2)
  have hpmap : Continuous (fun p : ℝ×ℝ => (2*p.1+2-S-a-p.2,p.2)) := by fun_prop
  have hc : Continuous (fun p : ℝ×ℝ => omissionForce .odd (2*p.1+2-S-a-p.2) p.2) :=
    (omissionForce_continuous .odd).comp hpmap
  have hG : Continuous G := by
    apply (((continuous_fst.pow 2).sub continuous_const).mul hc).div
      (continuous_const.max continuous_snd)
    intro p
    exact ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _))
  have hbnd : ∀ y ∈ Icc l Y, ∀ u ∈ Icc (1:ℝ) a, |G (y,u)| ≤ Y^2+|e| := by
    intro y hy u _hu
    have hy0 : 0 ≤ y := hl.trans hy.1
    have hp := omissionForce_nonnegative .odd (2*y+2-S-a-u) u
    have hu := ErdosOmissionTail.omissionForce_le_one .odd (2*y+2-S-a-u) u
    have hw := weight_abs_le (e := e) hy0 hy.2
    have hm : (1:ℝ) ≤ max 1 u := le_max_left _ _
    have hmpos : (0:ℝ) < max 1 u := by linarith
    dsimp only [G]
    rw [abs_div, abs_of_pos hmpos, abs_mul, abs_of_nonneg hp]
    calc |y^2-e| * omissionForce .odd (2*y+2-S-a-u) u / max 1 u
        ≤ |y^2-e| * omissionForce .odd (2*y+2-S-a-u) u := div_le_self (by positivity) hm
      _ ≤ (Y^2+|e|)*1 := mul_le_mul hw hu hp (by positivity)
      _ = _ := mul_one _
  have hs := bounded_rectangle_swap hG.measurable l Y 1 a (Y^2+|e|) hbnd
  have hs' : (∫ y : ℝ in l..Y, ∫ u : ℝ in 1..a, G (y,u)) =
      ∫ u : ℝ in 1..a, ∫ y : ℝ in l..Y, G (y,u) := by
    simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlY,
      ← intervalIntegral.integral_of_le ha1] using hs
  have hl' : (∫ y : ℝ in l..Y, (y^2-e)*gate omissionForce .even (2*y+2-S-a) a) =
      ∫ y : ℝ in l..Y, ∫ u : ℝ in 1..a, G (y,u) := by
    apply intervalIntegral.integral_congr
    intro y _hy
    dsimp only
    rw [gate, show upperCutoff .even (2*y+2-S-a) a = a from baseCutoff_on ha1 ha2,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _hu
    dsimp only [G, Side.flip]
    ring
  rw [hl', hs']
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ha1] at hu
  dsimp only
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro y _hy
  dsimp only [G]
  rw [max_eq_right hu.1]

/-- The window kernel with weight `y^2 - e`. -/
noncomputable def KE (e S a u c : ℝ) : ℝ :=
  (((S+a+u+2*c)^3-(S+2*a)^3)/12-e*(u+2*c-a))/(a*u*c^2)

theorem weighted_triple (e : ℝ) {S b Y : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hY : S/2+4 ≤ Y) :
    (∫ y in Icc (1:ℝ) Y, 2*(y^2-e)*terminalBlock (2*y+2-S) b) =
      ∫ a : ℝ in 1..b, ∫ u : ℝ in 1..a, ∫ c : ℝ in 1..u, KE e S a u c := by
  rw [weighted_outer e hS hb1 hb2 hY]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hb1] at ha
  have ha2 : a ≤ 2 := ha.2.trans hb2
  have hl : 0 ≤ S/2+a := by linarith [ha.1]
  have hlY : S/2+a ≤ Y := by linarith
  dsimp only
  rw [evenGate_swapE e S a (S/2+a) Y ha.1 ha2 hl hlY, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ha.1] at hu
  have hu2 : u ≤ 2 := hu.2.trans ha2
  have hw := integrated_force_window (S+a+u) (S/2+a) Y u e hl hu.1 hu2
    (by linarith [hu.1]) (by linarith)
  have hgap (y : ℝ) : 2*y+2-S-a-u = 2*y+2-(S+a+u) := by ring
  dsimp only
  simp_rw [hgap]
  rw [hw, ← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro c hc
  rw [uIcc_of_le hu.1] at hc
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have hc0 : c ≠ 0 := by linarith [hc.1]
  dsimp only [KE]
  field_simp
  ring

/-- The integrand of the fourth loss before the `x`-integral. -/
noncomputable def fourthH (p : ℝ×ℝ) : ℝ :=
  2*(p.1^2-1)*terminalBlock (2*p.1+2-p.2) p.2/(max 1 p.2)

theorem fourth_odd_zero : (∫ y in sourceDomain .odd, omissionDensity 3 .odd y) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y _
  have h := (omission_wrong_parity_zero 1).2 (2*y+2) 2
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at h
  simp only [omissionDensity, h, mul_zero]

theorem fourth_gate (y : ℝ) : gateIterate 3 omissionForce .even (2*y+2) 2 =
    ∫ x in (1:ℝ)..2, terminalBlock (2*y+2-x) x/(max 1 x) := by
  have hc : upperCutoff .even (2*y+2) 2 = 2 := by norm_num [upperCutoff]
  rw [show (3:ℕ) = 2+1 from rfl, gateIterate, gate, hc]
  rfl

theorem fourth_density (y : ℝ) : omissionDensity 3 .even y = ∫ x in Icc (1:ℝ) 2, fourthH (y,x) := by
  rw [omissionDensity, fourth_gate, intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [fourthH, sourceWeight]
  ring

/-- Continuity of the weighted integrand for an arbitrary continuous profile; stated for
    a variable `T` so that elaboration never unfolds `terminalBlock`. -/
theorem weighted_continuous {T : ℝ → ℝ → ℝ} (hT : Continuous (fun p : ℝ×ℝ => T p.1 p.2)) :
    Continuous (fun p : ℝ×ℝ => 2*(p.1^2-1)*T (2*p.1+2-p.2) p.2/(max 1 p.2)) := by
  have hpmap : Continuous (fun p : ℝ×ℝ => (2*p.1+2-p.2, p.2)) := by fun_prop
  have hc : Continuous (fun p : ℝ×ℝ => T (2*p.1+2-p.2) p.2) := hT.comp hpmap
  have hn : Continuous (fun p : ℝ×ℝ => 2*(p.1^2-1)*T (2*p.1+2-p.2) p.2) :=
    (continuous_const.mul ((continuous_fst.pow 2).sub continuous_const)).mul hc
  have hd : Continuous (fun p : ℝ×ℝ => max 1 p.2) := continuous_const.max continuous_snd
  exact hn.div hd (fun p => ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)))

theorem fourthH_continuous : Continuous fourthH :=
  weighted_continuous (T := terminalBlock) terminalBlock_continuous

theorem fourthH_bound : ∀ y ∈ Icc (1:ℝ) 5, ∀ x ∈ Icc (1:ℝ) 2, |fourthH (y,x)| ≤ 48 := by
  intro y hy x _hx
  have hp := terminalBlock_nonnegative (2*y+2-x) x
  have hu := terminalBlock_le_one (2*y+2-x) x
  have hw : 0 ≤ y^2-1 := by nlinarith [hy.1]
  have hw2 : y^2-1 ≤ 24 := by nlinarith [hy.2, hy.1]
  have hm : (1:ℝ) ≤ max 1 x := le_max_left _ _
  have hmpos : (0:ℝ) < max 1 x := by linarith
  have hnum : 0 ≤ 2*(y^2-1)*terminalBlock (2*y+2-x) x := mul_nonneg (mul_nonneg (by norm_num) hw) hp
  dsimp only [fourthH]
  rw [abs_of_nonneg (div_nonneg hnum hmpos.le)]
  calc 2*(y^2-1)*terminalBlock (2*y+2-x) x/(max 1 x) ≤ 2*(y^2-1)*terminalBlock (2*y+2-x) x :=
        div_le_self hnum hm
    _ ≤ 2*24*1 := by
        apply mul_le_mul (by linarith) hu hp (by norm_num)
    _ = 48 := by norm_num

theorem fourth_even_bounded :
    (∫ y in sourceDomain .even, omissionDensity 3 .even y) =
      ∫ y in Icc (1:ℝ) 5, ∫ x in Icc (1:ℝ) 2, fourthH (y,x) := by
  have hzero (y : ℝ) (hy : 5 < y) : omissionDensity 3 .even y = 0 := by
    rw [fourth_density y]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx2 : x ≤ 2 := hx.2
    dsimp only [fourthH]
    rw [terminalBlock_high (by linarith), mul_zero, zero_div]
  have hint : IntegrableOn (omissionDensity 3 .even) (Ioi (1:ℝ)) :=
    omissionDensity_integrable 3 .even
  have htail : (∫ y in Ioi (5:ℝ), omissionDensity 3 .even y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact hzero y hy
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hint (by norm_num : (1:ℝ) ≤ 5)
  rw [htail, sub_zero] at hsplit
  change (∫ y in Ioi (1:ℝ), omissionDensity 3 .even y) = _
  rw [hsplit, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc (fun y _ => fourth_density y)

theorem fourth_inner (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :
    (∫ y in Icc (1:ℝ) 5, fourthH (y,x)) =
      (∫ a in (1:ℝ)..x, ∫ u in (1:ℝ)..a, ∫ c in (1:ℝ)..u, K4 x a u c) / x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have ht := weighted_triple 1 (S := x) (b := x) (Y := 5) hx0.le hx.1 hx.2 (by linarith [hx.2])
  have he : (fun y : ℝ => fourthH (y,x)) = fun y => (2*(y^2-1)*terminalBlock (2*y+2-x) x)/x := by
    funext y
    dsimp only [fourthH]
    rw [max_eq_right hx.1]
  rw [he, integral_div, ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro a _
  apply intervalIntegral.integral_congr
  intro u _
  apply intervalIntegral.integral_congr
  intro c _
  simp only [KE, K4, one_mul]

theorem fourth_loss_iterated :
    omissionLossTerm 3 =
      ∫ x in (1:ℝ)..2, (∫ a in (1:ℝ)..x, ∫ u in (1:ℝ)..a, ∫ c in (1:ℝ)..u, K4 x a u c) / x := by
  have hswap := bounded_rectangle_swap fourthH_continuous.measurable 1 5 1 2 48 fourthH_bound
  unfold omissionLossTerm
  rw [fourth_odd_zero, add_zero, fourth_even_bounded, hswap,
    intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fourth_inner

/-- The fourth loss in closed form. -/
theorem fourth_loss_value : omissionLossTerm 3 = L4closed :=
  fourth_loss_iterated.trans iterated_eq

end LogGain.LossFour
