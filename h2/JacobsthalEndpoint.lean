-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLive

@[expose] public section

open Real

namespace Jacobsthal.Signed.Node

private theorem endpoint_power {point : ℝ} (large : 2 ≤ point) :
    (1 + 1 / point) ^ (3.04 : ℝ) ≤ 6 := by
  have positive : 0 < point := by linarith
  have bound : 1 + 1 / point ≤ 3 / 2 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) large]
  have unit : 1 ≤ 1 + 1 / point := le_add_of_nonneg_right (by positivity)
  refine (rpow_le_rpow_of_exponent_le unit (by norm_num : (3.04 : ℝ) ≤ (4 : ℕ))).trans ?_
  rw [rpow_natCast]
  exact (pow_le_pow_left₀ (by positivity) bound 4).trans (by norm_num)

private theorem endpoint_upper (state : ℝ) :
    Tilt.Hneg (state - 1) ≤ 18 * Tilt.Hplus state := by
  let start := max 3 (state - 1 - 1)
  have large : 3 ≤ start := le_max_left _ _
  have positive : 0 < start := by linarith
  have coefficient : 1.02 * (1 + 1 / start) / start ≤ 2 := by
    rw [div_le_iff₀ positive]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) large]
  have shift : exp (-start) ≤ 9 * exp (-state) := by
    have two : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add, ← sq]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 2).trans (by norm_num)
    have lower : state - 1 - 1 ≤ start := le_max_right _ _
    refine (exp_le_exp.mpr (show -start ≤ 2 + -state by linarith)).trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right two (exp_pos _).le
  calc
    Tilt.Hneg (state - 1) = (1.02 * (1 + 1 / start) / start) * exp (-start) := by
      change 1.02 * ((1 + 1 / start) * exp (-start) / start) = _
      ring
    _ ≤ 2 * (9 * exp (-state)) := mul_le_mul coefficient shift (exp_pos _).le (by norm_num)
    _ = _ := by unfold Tilt.Hplus; ring

private theorem endpoint_lower (state : ℝ) :
    Tilt.Hplus (max 3 (state - 1)) ≤ max 3 (state - 1) * Tilt.Hneg state := by
  let start := max 3 (state - 1)
  have positive : 0 < start := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have coefficient : 1 ≤ 1.02 * (1 + 1 / start) := by
    linarith [show 0 < 1 / start by positivity]
  calc
    Tilt.Hplus start ≤ (1.02 * (1 + 1 / start)) * exp (-start) :=
      le_mul_of_one_le_left (exp_pos _).le coefficient
    _ = start * Tilt.Hneg state := by
      change _ = start * (1.02 * ((1 + 1 / start) * exp (-start) / start))
      field_simp

theorem live_start {width : ℕ} {bottom : ℝ} {node : Node}
    (valid : Valid width bottom node) (active : ¬node.stopped) :
    liveFactor node.upper (leftEnd node) ≤ 1000 * (1 + log width / bottom) * gauge node := by
  let state := node.height / node.top
  have lower : 2 ≤ state := (le_div_iff₀ valid.top_pos).mpr (valid.margin active)
  have upper : state ≤ log width / bottom :=
    (div_le_div_of_nonneg_right valid.height_le valid.top_pos.le).trans
      (div_le_div_of_nonneg_left (valid.height_pos.le.trans valid.height_le)
        valid.bottom_pos valid.top_le)
  cases parity : node.upper with
  | true =>
    have triple : 3 ≤ state := (le_div_iff₀ valid.top_pos).mpr (valid.upper_margin active parity)
    simp only [liveFactor, leftEnd, gauge, parity, ite_true]
    have minus : 0 ≤ Tilt.Hneg (state - 1) :=
      mul_nonneg (by norm_num) (Tilt.minus_pos _).le
    refine (mul_le_mul (endpoint_power (show 2 ≤ state - 1 by linarith))
      (endpoint_upper state) minus (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  | false =>
    let start := max 3 (state - 1)
    have large : 2 ≤ start := le_trans (by norm_num) (le_max_left _ _)
    have limit : start ≤ 1 + log width / bottom := max_le (by linarith) (by linarith)
    simp only [liveFactor, leftEnd, gauge, parity, Bool.false_eq_true, ite_false]
    refine (mul_le_mul (endpoint_power large) (endpoint_lower state)
      (exp_pos _).le (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [large, limit])
      (mul_nonneg (by norm_num) (Tilt.minus_pos _).le)

end Jacobsthal.Signed.Node
