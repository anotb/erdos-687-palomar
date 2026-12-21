-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCatalog

@[expose] public section

open Finset Real Filter
open scoped Topology

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator

theorem reservoir_bound : ∀ᶠ ell : ℝ in atTop,
    (∑ prime ∈ reservoir ell, (prime : ℝ)⁻¹) ≤ ell := by
  filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop (200 * gap),
    eventually_ge_atTop (4 * (Erdos970.Mertens.M + Mertens.constant))] with ell large wide enough
  let reach := exp (0.008 * ell)
  have grows : gap ≤ reach := by unfold reach; linarith [add_one_le_exp (0.008 * ell)]
  have high : 1 ≤ reach + gap := by linarith [gap_large]
  have estimate := (abs_le.mp (Mertens.cumulative high)).2
  simp only [one_div] at estimate
  have price := log_le_log (by linarith : 0 < reach + gap)
    (show reach + gap ≤ 2 * reach by linarith)
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at price
  change (∑ prime ∈ Mertens.through (reach + gap), (prime : ℝ)⁻¹) ≤ ell
  linarith only [estimate, div_le_self Mertens.constant_nonneg high, price, log_two_lt_d9, enough, large]

theorem catalog_bound : ∀ᶠ ell : ℝ in atTop, ∀ height top : ℝ, ∀ chosen : Finset ℕ,
    Extension ell height top chosen →
    (∑ group ∈ (Square.retained chosen ell (height - top)).image (key ell),
      ((options group).card : ℝ)) ≤ exp (height - top + 1.01 * gain ell) := by
  have slow : Tendsto (fun ell : ℝ => log ell / ell) atTop (𝓝 0) := by
    simpa using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
  filter_upwards [reservoir_bound, eventually_ge_atTop (10 ^ 24 : ℝ),
    eventually_ge_atTop (10000000 * gap),
    slow.eventually_le_const (by norm_num : (0 : ℝ) < 0.0000001)]
    with ell light large wide tiny height top chosen eligible
  have pos : 0 < ell := by linarith
  have depthBound : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by positivity)
  have overhead : (depth ell : ℝ) * (gap + log ell) ≤ 0.01 * gain ell := by
    have short := (div_le_iff₀ pos).mp tiny
    refine (mul_le_mul_of_nonneg_left (by linarith :
      gap + log ell ≤ 0.0000004 * ell) (Nat.cast_nonneg (depth ell))).trans ?_
    unfold gain
    nlinarith only [mul_le_mul_of_nonneg_right depthBound pos.le]
  refine (catalog eligible large).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
    light (depth ell)) (exp_pos _).le).trans ?_
  rw [← exp_log pos, ← exp_nat_mul, ← exp_add, exp_le_exp]
  simp only [exp_log pos]
  linarith only [overhead]

end Jacobsthal.Cartesian
