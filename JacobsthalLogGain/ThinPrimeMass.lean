/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.LogGain
public import OAI.NumberTheory.Jacobsthal.Primes.HighPrimeRemoval

@[expose] public section

/-! The leading coefficient of the harmonic mass in a logarithmic band.
    Upstream's strong uniform estimate has more than the precision needed. -/
namespace LogGain.ExactMass
open Filter OAI.Erdos970
open ErdosPrimeInputs.PrimeErrorDecay ErdosPrimeInputs.PrimeAbel

private theorem small_error {c C ε : ℝ} (hc : 0 < c) (_hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, C * decay c z ≤ ε * Real.log (Real.log z) / Real.log z := by
  have hlim := Real.tendsto_log_atTop.eventually_ge_atTop
      (max (Real.exp 1) (24*C / (ε*c^4)))
  filter_upwards [hlim] with z hz
  let L := Real.log z
  have hEL : Real.exp 1 ≤ L := (le_max_left ..).trans hz
  have hL : 0 < L := (Real.exp_pos 1).trans_le hEL
  have hLL : 1 ≤ Real.log L := by simpa using Real.log_le_log (Real.exp_pos 1) hEL
  have hc4 : 0 < c^4 := pow_pos hc _
  have hs : (Real.sqrt L)^2 = L := Real.sq_sqrt hL.le
  have hfour := Real.pow_div_factorial_le_exp (c * Real.sqrt L) (mul_nonneg hc.le (Real.sqrt_nonneg L)) 4
  have hred : c^4 * L^2 ≤ 24 * Real.exp (c * Real.sqrt L) := by
    rw [mul_pow, show (Real.sqrt L)^4 = ((Real.sqrt L)^2)^2 by ring, hs] at hfour
    norm_num [Nat.factorial] at hfour
    linarith
  have hscale : 24*C ≤ L*(ε*c^4) := by
    exact (div_le_iff₀ (mul_pos he hc4)).mp ((le_max_right ..).trans hz)
  have hbound : C*L ≤ ε*Real.exp (c*Real.sqrt L) := by
    have h1 := mul_le_mul_of_nonneg_right hscale hL.le
    have h2 := mul_le_mul_of_nonneg_left hred he.le
    nlinarith only [h1,h2]
  change C * Real.exp (-c * Real.sqrt L) ≤ ε * Real.log L / L
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) hL).mpr
  calc C * L ≤ ε * Real.exp (c * Real.sqrt L) := hbound
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hLL (mul_nonneg he.le (Real.exp_pos (c * Real.sqrt L)).le)]

/-- For fixed κ>0 the harmonic sum from z to x≤z(log z)^κ, uniformly in x,
is eventually at most (κ+ε) log(log z)/log z for every ε>0. -/
theorem sharp_mass (κ ε : ℝ) (_hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ x : ℕ, z ≤ x → (x : ℝ) ≤ z * (Real.log z)^κ →
      (∑ p ∈ band z x, (p : ℝ)⁻¹) ≤ (κ+ε)*Real.log (Real.log z)/Real.log z := by
  obtain ⟨c,C,A,hc,hC,_,_,hmu⟩ := uniform_prime_interval_error
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop (Real.exp 1), small_error hc hC he]
    with z hA hz hsmall
  intro x hzx hx
  have hz0 := (Real.exp_pos 1).trans hz
  have hL : 0 < Real.log z := by have h := Real.log_lt_log (Real.exp_pos 1) hz; simpa using (by linarith [Real.log_exp (1:ℝ)] : 0 < Real.log z)
  have hx0 := hz0.trans_le hzx
  have hxL := hL.trans_le (Real.log_le_log hz0 hzx)
  have h := (le_abs_self _).trans (hmu z x hA hzx)
  have hb : (∑ p ∈ band z x, (p:ℝ)⁻¹) = reciprocalPrimes z x := by
    simp only [band, reciprocalPrimes, Nat.floor_natCast]
  rw [hb]
  have hxupper := Real.log_le_log hx0 hx
  rw [Real.log_mul hz0.ne' (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow hL] at hxupper
  have hshift : Real.log (Real.log x) - Real.log (Real.log z) ≤ κ * Real.log (Real.log z)/Real.log z := by
    rw [← Real.log_div hxL.ne' hL.ne']
    have ht := Real.log_le_sub_one_of_pos (div_pos hxL hL)
    refine ht.trans ?_
    rw [div_sub_one hL.ne']
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  calc reciprocalPrimes z x ≤ (Real.log (Real.log x) - Real.log (Real.log z)) + C * decay c z := by linarith
    _ ≤ κ*Real.log (Real.log z)/Real.log z + ε*Real.log (Real.log z)/Real.log z := add_le_add hshift hsmall
    _ = _ := by ring

end LogGain.ExactMass
