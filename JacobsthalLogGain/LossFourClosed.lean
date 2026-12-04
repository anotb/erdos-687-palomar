/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

/-! Closed form of the fourth first-omission loss as a four-fold iterated integral.
    The primitives were produced by exact rational integration in the ring
    `ℚ[t^{±1}, log t]`; every step is checked here by differentiation. -/
namespace LogGain.LossFour
open MeasureTheory Set

/-- The fourth loss kernel, including the even-side correction `-(u+2c-a)`. -/
noncomputable def K4 (x a u c : ℝ) : ℝ :=
  (((x+a+u+2*c)^3-(x+2*a)^3)/12-(u+2*c-a))/(a*u*c^2)

noncomputable def P1 (x a u c : ℝ) : ℝ :=
  (((1:ℝ)/3) * (a^1)⁻¹ * (u^1)⁻¹ * c^2)
  + ((1:ℝ) * (a^1)⁻¹ * (c^1)⁻¹)
  + ((1:ℝ) * (a^1)⁻¹ * c^1)
  + (((-1:ℝ)/12) * (a^1)⁻¹ * u^2 * (c^1)⁻¹)
  + ((-1:ℝ) * (u^1)⁻¹ * (c^1)⁻¹)
  + ((1:ℝ) * (u^1)⁻¹ * c^1)
  + (((-1:ℝ)/4) * u^1 * (c^1)⁻¹)
  + (((-1:ℝ)/4) * a^1 * (c^1)⁻¹)
  + (((7:ℝ)/12) * a^2 * (u^1)⁻¹ * (c^1)⁻¹)
  + ((1:ℝ) * x^1 * (a^1)⁻¹ * (u^1)⁻¹ * c^1)
  + (((-1:ℝ)/4) * x^1 * (a^1)⁻¹ * u^1 * (c^1)⁻¹)
  + (((-1:ℝ)/2) * x^1 * (c^1)⁻¹)
  + (((3:ℝ)/4) * x^1 * a^1 * (u^1)⁻¹ * (c^1)⁻¹)
  + (((-1:ℝ)/4) * x^2 * (a^1)⁻¹ * (c^1)⁻¹)
  + (((1:ℝ)/4) * x^2 * (u^1)⁻¹ * (c^1)⁻¹)
  + ((-2:ℝ) * (a^1)⁻¹ * (u^1)⁻¹ * (Real.log c)^1)
  + (((1:ℝ)/2) * (a^1)⁻¹ * u^1 * (Real.log c)^1)
  + ((1:ℝ) * (Real.log c)^1)
  + (((1:ℝ)/2) * a^1 * (u^1)⁻¹ * (Real.log c)^1)
  + ((1:ℝ) * x^1 * (a^1)⁻¹ * (Real.log c)^1)
  + ((1:ℝ) * x^1 * (u^1)⁻¹ * (Real.log c)^1)
  + (((1:ℝ)/2) * x^2 * (a^1)⁻¹ * (u^1)⁻¹ * (Real.log c)^1)

noncomputable def M1 (x a u : ℝ) : ℝ :=
  (((2:ℝ)/3) * (a^1)⁻¹ * (u^1)⁻¹)
  + ((-2:ℝ) * (a^1)⁻¹)
  + (((5:ℝ)/4) * (a^1)⁻¹ * u^1)
  + (((1:ℝ)/12) * (a^1)⁻¹ * u^2)
  + ((-1:ℝ) * (u^2)⁻¹)
  + (((3:ℝ)/4))
  + (((1:ℝ)/4) * u^1)
  + (((-1:ℝ)/4) * a^1 * (u^1)⁻¹)
  + (((1:ℝ)/4) * a^1)
  + (((7:ℝ)/12) * a^2 * (u^2)⁻¹)
  + (((-7:ℝ)/12) * a^2 * (u^1)⁻¹)
  + ((-1:ℝ) * x^1 * (a^1)⁻¹ * (u^1)⁻¹)
  + (((3:ℝ)/4) * x^1 * (a^1)⁻¹)
  + (((1:ℝ)/4) * x^1 * (a^1)⁻¹ * u^1)
  + (((-1:ℝ)/2) * x^1 * (u^1)⁻¹)
  + (((1:ℝ)/2) * x^1)
  + (((3:ℝ)/4) * x^1 * a^1 * (u^2)⁻¹)
  + (((-3:ℝ)/4) * x^1 * a^1 * (u^1)⁻¹)
  + (((-1:ℝ)/4) * x^2 * (a^1)⁻¹ * (u^1)⁻¹)
  + (((1:ℝ)/4) * x^2 * (a^1)⁻¹)
  + (((1:ℝ)/4) * x^2 * (u^2)⁻¹)
  + (((-1:ℝ)/4) * x^2 * (u^1)⁻¹)
  + ((-2:ℝ) * (a^1)⁻¹ * (u^1)⁻¹ * (Real.log u)^1)
  + (((1:ℝ)/2) * (a^1)⁻¹ * u^1 * (Real.log u)^1)
  + ((1:ℝ) * (Real.log u)^1)
  + (((1:ℝ)/2) * a^1 * (u^1)⁻¹ * (Real.log u)^1)
  + ((1:ℝ) * x^1 * (a^1)⁻¹ * (Real.log u)^1)
  + ((1:ℝ) * x^1 * (u^1)⁻¹ * (Real.log u)^1)
  + (((1:ℝ)/2) * x^2 * (a^1)⁻¹ * (u^1)⁻¹ * (Real.log u)^1)

noncomputable def P2 (x a u : ℝ) : ℝ :=
  ((-2:ℝ) * (a^1)⁻¹ * u^1)
  + (((1:ℝ)/2) * (a^1)⁻¹ * u^2)
  + (((1:ℝ)/36) * (a^1)⁻¹ * u^3)
  + ((1:ℝ) * (u^1)⁻¹)
  + (((-1:ℝ)/4) * u^1)
  + (((1:ℝ)/8) * u^2)
  + (((1:ℝ)/4) * a^1 * u^1)
  + (((-7:ℝ)/12) * a^2 * (u^1)⁻¹)
  + (((-1:ℝ)/4) * x^1 * (a^1)⁻¹ * u^1)
  + (((1:ℝ)/8) * x^1 * (a^1)⁻¹ * u^2)
  + (((1:ℝ)/2) * x^1 * u^1)
  + (((-3:ℝ)/4) * x^1 * a^1 * (u^1)⁻¹)
  + (((1:ℝ)/4) * x^2 * (a^1)⁻¹ * u^1)
  + (((-1:ℝ)/4) * x^2 * (u^1)⁻¹)
  + (((2:ℝ)/3) * (a^1)⁻¹ * (Real.log u)^1)
  + (((1:ℝ)/4) * (a^1)⁻¹ * u^2 * (Real.log u)^1)
  + ((1:ℝ) * u^1 * (Real.log u)^1)
  + (((-1:ℝ)/4) * a^1 * (Real.log u)^1)
  + (((-7:ℝ)/12) * a^2 * (Real.log u)^1)
  + ((-1:ℝ) * x^1 * (a^1)⁻¹ * (Real.log u)^1)
  + ((1:ℝ) * x^1 * (a^1)⁻¹ * u^1 * (Real.log u)^1)
  + (((-1:ℝ)/2) * x^1 * (Real.log u)^1)
  + (((-3:ℝ)/4) * x^1 * a^1 * (Real.log u)^1)
  + (((-1:ℝ)/4) * x^2 * (a^1)⁻¹ * (Real.log u)^1)
  + (((-1:ℝ)/4) * x^2 * (Real.log u)^1)
  + ((-1:ℝ) * (a^1)⁻¹ * (Real.log u)^2)
  + (((1:ℝ)/4) * a^1 * (Real.log u)^2)
  + (((1:ℝ)/2) * x^1 * (Real.log u)^2)
  + (((1:ℝ)/4) * x^2 * (a^1)⁻¹ * (Real.log u)^2)

noncomputable def M2 (x a : ℝ) : ℝ :=
  (((89:ℝ)/36) * (a^1)⁻¹)
  + (((-23:ℝ)/8))
  + (((-7:ℝ)/12) * a^1)
  + (((71:ℝ)/72) * a^2)
  + (((1:ℝ)/8) * x^1 * (a^1)⁻¹)
  + (((-3:ℝ)/2) * x^1)
  + (((11:ℝ)/8) * x^1 * a^1)
  + (((-1:ℝ)/2) * x^2 * (a^1)⁻¹)
  + (((1:ℝ)/2) * x^2)
  + (((2:ℝ)/3) * (a^1)⁻¹ * (Real.log a)^1)
  + ((1:ℝ) * a^1 * (Real.log a)^1)
  + (((-7:ℝ)/12) * a^2 * (Real.log a)^1)
  + ((-1:ℝ) * x^1 * (a^1)⁻¹ * (Real.log a)^1)
  + (((1:ℝ)/2) * x^1 * (Real.log a)^1)
  + (((-3:ℝ)/4) * x^1 * a^1 * (Real.log a)^1)
  + (((-1:ℝ)/4) * x^2 * (a^1)⁻¹ * (Real.log a)^1)
  + (((-1:ℝ)/4) * x^2 * (Real.log a)^1)
  + ((-1:ℝ) * (a^1)⁻¹ * (Real.log a)^2)
  + (((1:ℝ)/4) * a^1 * (Real.log a)^2)
  + (((1:ℝ)/2) * x^1 * (Real.log a)^2)
  + (((1:ℝ)/4) * x^2 * (a^1)⁻¹ * (Real.log a)^2)

noncomputable def P3 (x a : ℝ) : ℝ :=
  (((-23:ℝ)/8) * a^1)
  + (((-23:ℝ)/48) * a^2)
  + (((85:ℝ)/216) * a^3)
  + ((-1:ℝ) * x^1 * a^1)
  + (((7:ℝ)/8) * x^1 * a^2)
  + (((3:ℝ)/4) * x^2 * a^1)
  + (((89:ℝ)/36) * (Real.log a)^1)
  + (((3:ℝ)/8) * a^2 * (Real.log a)^1)
  + (((-7:ℝ)/36) * a^3 * (Real.log a)^1)
  + (((1:ℝ)/8) * x^1 * (Real.log a)^1)
  + (((-1:ℝ)/2) * x^1 * a^1 * (Real.log a)^1)
  + (((-3:ℝ)/8) * x^1 * a^2 * (Real.log a)^1)
  + (((-1:ℝ)/2) * x^2 * (Real.log a)^1)
  + (((-1:ℝ)/4) * x^2 * a^1 * (Real.log a)^1)
  + (((1:ℝ)/3) * (Real.log a)^2)
  + (((1:ℝ)/8) * a^2 * (Real.log a)^2)
  + (((-1:ℝ)/2) * x^1 * (Real.log a)^2)
  + (((1:ℝ)/2) * x^1 * a^1 * (Real.log a)^2)
  + (((-1:ℝ)/8) * x^2 * (Real.log a)^2)
  + (((-1:ℝ)/3) * (Real.log a)^3)
  + (((1:ℝ)/12) * x^2 * (Real.log a)^3)

noncomputable def M3 (x : ℝ) : ℝ :=
  (((1279:ℝ)/432))
  + (((-11:ℝ)/4) * x^1)
  + (((-107:ℝ)/48) * x^2)
  + (((109:ℝ)/54) * x^3)
  + (((89:ℝ)/36) * (Real.log x)^1)
  + (((1:ℝ)/8) * x^1 * (Real.log x)^1)
  + (((-5:ℝ)/8) * x^2 * (Real.log x)^1)
  + (((-59:ℝ)/72) * x^3 * (Real.log x)^1)
  + (((1:ℝ)/3) * (Real.log x)^2)
  + (((-1:ℝ)/2) * x^1 * (Real.log x)^2)
  + (((1:ℝ)/2) * x^2 * (Real.log x)^2)
  + (((-1:ℝ)/3) * (Real.log x)^3)
  + (((1:ℝ)/12) * x^2 * (Real.log x)^3)

noncomputable def P4 (x : ℝ) : ℝ :=
  (((-31:ℝ)/8) * x^1)
  + (((-83:ℝ)/96) * x^2)
  + (((55:ℝ)/72) * x^3)
  + (((1279:ℝ)/432) * (Real.log x)^1)
  + (((9:ℝ)/8) * x^1 * (Real.log x)^1)
  + (((-1:ℝ)/2) * x^2 * (Real.log x)^1)
  + (((-59:ℝ)/216) * x^3 * (Real.log x)^1)
  + (((89:ℝ)/72) * (Real.log x)^2)
  + (((-1:ℝ)/2) * x^1 * (Real.log x)^2)
  + (((3:ℝ)/16) * x^2 * (Real.log x)^2)
  + (((1:ℝ)/9) * (Real.log x)^3)
  + (((1:ℝ)/24) * x^2 * (Real.log x)^3)
  + (((-1:ℝ)/12) * (Real.log x)^4)

set_option maxHeartbeats 4000000 in
theorem P1_deriv (x a u c : ℝ) (ha : 0 < a) (hu : 0 < u) (hc : 0 < c) :
    HasDerivAt (fun c : ℝ => P1 x a u c) (K4 x a u c) c := by
  unfold K4
  have h0 := ((hasDerivAt_const c (((1:ℝ)/3) * (a^1)⁻¹ * (u^1)⁻¹)).mul (hasDerivAt_pow 2 c))
  have h1 := ((hasDerivAt_const c ((1:ℝ) * (a^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h2 := ((hasDerivAt_const c ((1:ℝ) * (a^1)⁻¹)).mul (hasDerivAt_pow 1 c))
  have h3 := ((hasDerivAt_const c (((-1:ℝ)/12) * (a^1)⁻¹ * u^2)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h4 := ((hasDerivAt_const c ((-1:ℝ) * (u^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h5 := ((hasDerivAt_const c ((1:ℝ) * (u^1)⁻¹)).mul (hasDerivAt_pow 1 c))
  have h6 := ((hasDerivAt_const c (((-1:ℝ)/4) * u^1)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h7 := ((hasDerivAt_const c (((-1:ℝ)/4) * a^1)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h8 := ((hasDerivAt_const c (((7:ℝ)/12) * a^2 * (u^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h9 := ((hasDerivAt_const c ((1:ℝ) * x^1 * (a^1)⁻¹ * (u^1)⁻¹)).mul (hasDerivAt_pow 1 c))
  have h10 := ((hasDerivAt_const c (((-1:ℝ)/4) * x^1 * (a^1)⁻¹ * u^1)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h11 := ((hasDerivAt_const c (((-1:ℝ)/2) * x^1)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h12 := ((hasDerivAt_const c (((3:ℝ)/4) * x^1 * a^1 * (u^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h13 := ((hasDerivAt_const c (((-1:ℝ)/4) * x^2 * (a^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h14 := ((hasDerivAt_const c (((1:ℝ)/4) * x^2 * (u^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h15 := ((hasDerivAt_const c ((-2:ℝ) * (a^1)⁻¹ * (u^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h16 := ((hasDerivAt_const c (((1:ℝ)/2) * (a^1)⁻¹ * u^1)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h17 := ((hasDerivAt_const c ((1:ℝ))).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h18 := ((hasDerivAt_const c (((1:ℝ)/2) * a^1 * (u^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h19 := ((hasDerivAt_const c ((1:ℝ) * x^1 * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h20 := ((hasDerivAt_const c ((1:ℝ) * x^1 * (u^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h21 := ((hasDerivAt_const c (((1:ℝ)/2) * x^2 * (a^1)⁻¹ * (u^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have hd := (((((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18).add h19).add h20).add h21)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
theorem P2_deriv (x a u : ℝ) (hx : 0 < x) (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => P2 x a u) (M1 x a u) u := by
  unfold M1
  have h0 := ((hasDerivAt_const u ((-2:ℝ) * (a^1)⁻¹)).mul (hasDerivAt_pow 1 u))
  have h1 := ((hasDerivAt_const u (((1:ℝ)/2) * (a^1)⁻¹)).mul (hasDerivAt_pow 2 u))
  have h2 := ((hasDerivAt_const u (((1:ℝ)/36) * (a^1)⁻¹)).mul (hasDerivAt_pow 3 u))
  have h3 := ((hasDerivAt_const u ((1:ℝ))).mul ((hasDerivAt_pow 1 u).inv (pow_ne_zero 1 hu.ne')))
  have h4 := ((hasDerivAt_const u (((-1:ℝ)/4))).mul (hasDerivAt_pow 1 u))
  have h5 := ((hasDerivAt_const u (((1:ℝ)/8))).mul (hasDerivAt_pow 2 u))
  have h6 := ((hasDerivAt_const u (((1:ℝ)/4) * a^1)).mul (hasDerivAt_pow 1 u))
  have h7 := ((hasDerivAt_const u (((-7:ℝ)/12) * a^2)).mul ((hasDerivAt_pow 1 u).inv (pow_ne_zero 1 hu.ne')))
  have h8 := ((hasDerivAt_const u (((-1:ℝ)/4) * x^1 * (a^1)⁻¹)).mul (hasDerivAt_pow 1 u))
  have h9 := ((hasDerivAt_const u (((1:ℝ)/8) * x^1 * (a^1)⁻¹)).mul (hasDerivAt_pow 2 u))
  have h10 := ((hasDerivAt_const u (((1:ℝ)/2) * x^1)).mul (hasDerivAt_pow 1 u))
  have h11 := ((hasDerivAt_const u (((-3:ℝ)/4) * x^1 * a^1)).mul ((hasDerivAt_pow 1 u).inv (pow_ne_zero 1 hu.ne')))
  have h12 := ((hasDerivAt_const u (((1:ℝ)/4) * x^2 * (a^1)⁻¹)).mul (hasDerivAt_pow 1 u))
  have h13 := ((hasDerivAt_const u (((-1:ℝ)/4) * x^2)).mul ((hasDerivAt_pow 1 u).inv (pow_ne_zero 1 hu.ne')))
  have h14 := ((hasDerivAt_const u (((2:ℝ)/3) * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h15 := (((hasDerivAt_const u (((1:ℝ)/4) * (a^1)⁻¹)).mul (hasDerivAt_pow 2 u)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h16 := (((hasDerivAt_const u ((1:ℝ))).mul (hasDerivAt_pow 1 u)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h17 := ((hasDerivAt_const u (((-1:ℝ)/4) * a^1)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h18 := ((hasDerivAt_const u (((-7:ℝ)/12) * a^2)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h19 := ((hasDerivAt_const u ((-1:ℝ) * x^1 * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h20 := (((hasDerivAt_const u ((1:ℝ) * x^1 * (a^1)⁻¹)).mul (hasDerivAt_pow 1 u)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h21 := ((hasDerivAt_const u (((-1:ℝ)/2) * x^1)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h22 := ((hasDerivAt_const u (((-3:ℝ)/4) * x^1 * a^1)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h23 := ((hasDerivAt_const u (((-1:ℝ)/4) * x^2 * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h24 := ((hasDerivAt_const u (((-1:ℝ)/4) * x^2)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h25 := ((hasDerivAt_const u ((-1:ℝ) * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 2))
  have h26 := ((hasDerivAt_const u (((1:ℝ)/4) * a^1)).mul ((Real.hasDerivAt_log hu.ne').pow 2))
  have h27 := ((hasDerivAt_const u (((1:ℝ)/2) * x^1)).mul ((Real.hasDerivAt_log hu.ne').pow 2))
  have h28 := ((hasDerivAt_const u (((1:ℝ)/4) * x^2 * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 2))
  have hd := ((((((((((((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18).add h19).add h20).add h21).add h22).add h23).add h24).add h25).add h26).add h27).add h28)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
theorem P3_deriv (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    HasDerivAt (fun a : ℝ => P3 x a) (M2 x a) a := by
  unfold M2
  have h0 := ((hasDerivAt_const a (((-23:ℝ)/8))).mul (hasDerivAt_pow 1 a))
  have h1 := ((hasDerivAt_const a (((-23:ℝ)/48))).mul (hasDerivAt_pow 2 a))
  have h2 := ((hasDerivAt_const a (((85:ℝ)/216))).mul (hasDerivAt_pow 3 a))
  have h3 := ((hasDerivAt_const a ((-1:ℝ) * x^1)).mul (hasDerivAt_pow 1 a))
  have h4 := ((hasDerivAt_const a (((7:ℝ)/8) * x^1)).mul (hasDerivAt_pow 2 a))
  have h5 := ((hasDerivAt_const a (((3:ℝ)/4) * x^2)).mul (hasDerivAt_pow 1 a))
  have h6 := ((hasDerivAt_const a (((89:ℝ)/36))).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h7 := (((hasDerivAt_const a (((3:ℝ)/8))).mul (hasDerivAt_pow 2 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h8 := (((hasDerivAt_const a (((-7:ℝ)/36))).mul (hasDerivAt_pow 3 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h9 := ((hasDerivAt_const a (((1:ℝ)/8) * x^1)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h10 := (((hasDerivAt_const a (((-1:ℝ)/2) * x^1)).mul (hasDerivAt_pow 1 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h11 := (((hasDerivAt_const a (((-3:ℝ)/8) * x^1)).mul (hasDerivAt_pow 2 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h12 := ((hasDerivAt_const a (((-1:ℝ)/2) * x^2)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h13 := (((hasDerivAt_const a (((-1:ℝ)/4) * x^2)).mul (hasDerivAt_pow 1 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h14 := ((hasDerivAt_const a (((1:ℝ)/3))).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h15 := (((hasDerivAt_const a (((1:ℝ)/8))).mul (hasDerivAt_pow 2 a)).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h16 := ((hasDerivAt_const a (((-1:ℝ)/2) * x^1)).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h17 := (((hasDerivAt_const a (((1:ℝ)/2) * x^1)).mul (hasDerivAt_pow 1 a)).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h18 := ((hasDerivAt_const a (((-1:ℝ)/8) * x^2)).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h19 := ((hasDerivAt_const a (((-1:ℝ)/3))).mul ((Real.hasDerivAt_log ha.ne').pow 3))
  have h20 := ((hasDerivAt_const a (((1:ℝ)/12) * x^2)).mul ((Real.hasDerivAt_log ha.ne').pow 3))
  have hd := ((((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18).add h19).add h20)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
theorem P4_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => P4 x) (M3 x / x) x := by
  unfold M3
  have h0 := ((hasDerivAt_const x (((-31:ℝ)/8))).mul (hasDerivAt_pow 1 x))
  have h1 := ((hasDerivAt_const x (((-83:ℝ)/96))).mul (hasDerivAt_pow 2 x))
  have h2 := ((hasDerivAt_const x (((55:ℝ)/72))).mul (hasDerivAt_pow 3 x))
  have h3 := ((hasDerivAt_const x (((1279:ℝ)/432))).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h4 := (((hasDerivAt_const x (((9:ℝ)/8))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h5 := (((hasDerivAt_const x (((-1:ℝ)/2))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h6 := (((hasDerivAt_const x (((-59:ℝ)/216))).mul (hasDerivAt_pow 3 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h7 := ((hasDerivAt_const x (((89:ℝ)/72))).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h8 := (((hasDerivAt_const x (((-1:ℝ)/2))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h9 := (((hasDerivAt_const x (((3:ℝ)/16))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h10 := ((hasDerivAt_const x (((1:ℝ)/9))).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h11 := (((hasDerivAt_const x (((1:ℝ)/24))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h12 := ((hasDerivAt_const x (((-1:ℝ)/12))).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have hd := ((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring


theorem int_c (x : ℝ) {a u : ℝ} (ha : 0 < a) (hu : 1 ≤ u) :
    (∫ c in (1:ℝ)..u, K4 x a u c) = M1 x a u := by
  have hu0 : 0 < u := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun c => P1 x a u c)]
  · unfold P1 M1
    simp only [Real.log_one, one_pow, inv_one, mul_one, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    field_simp
    ring
  · intro c hc
    rw [uIcc_of_le hu] at hc
    exact P1_deriv x a u c ha hu0 (by linarith [hc.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    intro c hc
    have hc0 : c ≠ 0 := by linarith [hc.1]
    apply ContinuousAt.continuousWithinAt
    unfold K4
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact mul_ne_zero (mul_ne_zero ha.ne' hu0.ne') (pow_ne_zero 2 hc0)

theorem int_u {x a : ℝ} (hx : 0 < x) (ha : 1 ≤ a) :
    (∫ u in (1:ℝ)..a, M1 x a u) = M2 x a := by
  have ha0 : 0 < a := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => P2 x a u)]
  · unfold P2 M2
    simp only [Real.log_one, one_pow, inv_one, mul_one, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    field_simp
    ring
  · intro u hu
    rw [uIcc_of_le ha] at hu
    exact P2_deriv x a u hx ha0 (by linarith [hu.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    apply ContinuousAt.continuousWithinAt
    unfold M1
    fun_prop (disch := simp_all)

theorem int_a {x : ℝ} (hx : 1 ≤ x) :
    (∫ a in (1:ℝ)..x, M2 x a) = M3 x := by
  have hx0 : 0 < x := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a => P3 x a)]
  · unfold P3 M3
    simp only [Real.log_one, one_pow, inv_one, mul_one, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    field_simp
    ring
  · intro a ha
    rw [uIcc_of_le hx] at ha
    exact P3_deriv x a hx0 (by linarith [ha.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    intro a ha
    have ha0 : a ≠ 0 := by linarith [ha.1]
    apply ContinuousAt.continuousWithinAt
    unfold M2
    fun_prop (disch := simp_all)

/-- The closed form of the fourth loss. -/
noncomputable def L4closed : ℝ :=
  -(323:ℝ)/288 + (443:ℝ)/432*Real.log 2 + (71:ℝ)/72*(Real.log 2)^2
    + (5:ℝ)/18*(Real.log 2)^3 - (1:ℝ)/12*(Real.log 2)^4

theorem int_x : (∫ x in (1:ℝ)..2, M3 x / x) = L4closed := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P4)]
  · unfold P4 L4closed
    simp only [Real.log_one, one_pow, inv_one, mul_one, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    field_simp
    ring
  · intro x hx
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    exact P4_deriv x (by linarith [hx.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    unfold M3
    fun_prop (disch := simp_all)

theorem iterated_eq :
    (∫ x in (1:ℝ)..2, (∫ a in (1:ℝ)..x, ∫ u in (1:ℝ)..a, ∫ c in (1:ℝ)..u, K4 x a u c) / x)
      = L4closed := by
  rw [← int_x]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  dsimp only
  congr 1
  rw [← int_a hx.1]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hx.1] at ha
  dsimp only
  rw [← int_u hx0 ha.1]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ha.1] at hu
  exact int_c x (by linarith [ha.1]) hu.1


end LogGain.LossFour
