-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEulerBelow
public import JacobsthalThetaInterval
public import JacobsthalLogInterval

@[expose] public section

open Real Finset Filter H2ANT.PrimeDistribution
open scoped Topology

noncomputable section

namespace Jacobsthal.Signed.Boundary.Linear

theorem tiny_endpoint (power : ℕ) :
    ∀ᶠ point : ℝ in atTop, 2 / point ≤ 1 / log point ^ power := by
  have tends := (isLittleO_pow_log_id_atTop (n := power)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tends.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with point high small
  have pos := zero_lt_one.trans high
  have logPos := log_pos high
  change log point ^ power / point ≤ 1 / 2 at small
  rw [div_le_div_iff₀ pos (by norm_num)] at small
  rw [div_le_div_iff₀ pos (by positivity)]
  linarith only [small]

theorem precise_log (power : ℕ) : ∀ᶠ point : ℝ in atTop,
    |log (∏ prime ∈ Nat.primesLE ⌊point⌋₊, (1 - (prime : ℝ)⁻¹)) -
      (-log (log point) - eulerMascheroniConstant)| ≤ 6 / log point ^ power := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), theta_interval power, tiny_endpoint power]
    with point big estimate small
  have pos := log_pos (show 1 < point by linarith)
  have vanishes : Tendsto (fun right : ℝ => (2 * mertensOneBound + 1) / log right)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  obtain ⟨right, order, tiny⟩ := ((eventually_ge_atTop point).and
    (vanishes.eventually_le_const (show 0 < 1 / log point ^ power by positivity))).exists
  have primes := abs_le.mp (estimate right order)
  have changeProduct := abs_le.mp ((log_interval big order).trans small)
  have anchor := abs_le.mp ((abs_log_mertens_three_sub_le (big.trans order)).trans tiny)
  rw [abs_le]
  simp only [div_eq_mul_inv] at primes changeProduct anchor ⊢
  constructor <;> linarith only [primes, changeProduct, anchor]

theorem log_dominates {first last : ℝ} (low : 0 < first) (high : last ≤ 1)
    (order : first ≤ last) : last - first ≤ log last - log first := by
  have pos := low.trans_le order
  have step := log_le_sub_one_of_pos (div_pos low pos)
  rw [log_div low.ne' pos.ne', le_sub_iff_add_le, le_div_iff₀ pos] at step
  have small := log_le_log low order
  have bound := mul_le_of_le_one_right (sub_nonneg.mpr small) high
  linarith only [step, bound]

theorem exp_comparison {first last : ℝ} (left : first ∈ Set.Ioc (0 : ℝ) 1)
    (right : last ∈ Set.Ioc (0 : ℝ) 1) :
    |first - last| ≤ |log first - log last| := by
  rcases le_total first last with order | order
  · rw [abs_of_nonpos (sub_nonpos.mpr order), abs_of_nonpos (sub_nonpos.mpr (log_le_log left.1 order))]
    linarith only [log_dominates left.1 right.2 order]
  · rw [abs_of_nonneg (sub_nonneg.mpr order), abs_of_nonneg (sub_nonneg.mpr (log_le_log right.1 order))]
    exact log_dominates right.1 left.2 order

theorem strong_product (power : ℕ) : ∀ᶠ top : ℝ in atTop,
    |strictProduct top - exp (-eulerMascheroniConstant) / top| ≤ 7 / top ^ power := by
  filter_upwards [eventually_ge_atTop (exp (-eulerMascheroniConstant)),
    tendsto_exp_atTop.eventually (precise_log power),
    tendsto_exp_atTop.eventually (tiny_endpoint power)] with top high raw short
  have pos := (exp_pos _).trans_le high
  rw [log_exp] at raw short
  have factor : exp (-eulerMascheroniConstant) / top ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one pos).mpr high⟩
  have bound := exp_comparison (product_range (Nat.primesLE ⌊exp top⌋₊)
    (fun _ member => Nat.prime_of_mem_primesLE member)) factor
  rw [log_div (exp_pos _).ne' pos.ne', log_exp,
    show -eulerMascheroniConstant - log top = -log top - eulerMascheroniConstant by ring] at bound
  refine (abs_sub_le _ _ _).trans ((add_le_add (endpoint_error top)
    (bound.trans raw)).trans ?_)
  have one : 1 / exp top ≤ 2 / exp top :=
    div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le
  exact (add_le_add_left (one.trans short) _).trans_eq (by ring)

theorem floor_sqrt : ∀ᶠ height : ℝ in atTop, √height ≤ floorLog height := by
  have tends := (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tends.eventually_le_const (show (0 : ℝ) < 1 / 1000000 by norm_num)] with height high small
  have pos := zero_lt_one.trans high
  have logPos := log_pos high
  change log height ^ 2 / height ≤ 1 / 1000000 at small
  rw [div_le_div_iff₀ pos (by norm_num)] at small
  have square : 1000 * log height ≤ √height :=
    (le_sqrt (by positivity) pos.le).mpr (by linarith only [small])
  rw [floorLog, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left square (sqrt_nonneg _)).trans_eq (mul_self_sqrt pos.le)

private theorem reduce_power {height top : ℝ} (pos : 0 < height) (bottom : √height ≤ top)
    (power : ℕ) : 7 / top ^ power ≤ 7 / height ^ ((1 / 2 : ℝ) * (power : ℝ)) := by
  rw [Real.rpow_mul_natCast pos.le, ← sqrt_eq_rpow]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (sqrt_pos_of_pos pos) power)
    (pow_le_pow_left₀ (sqrt_nonneg _) bottom power)

theorem uniform_product : ∀ᶠ height : ℝ in atTop, ∀ top : ℝ, floorLog height ≤ top →
    |strictProduct top - exp (-eulerMascheroniConstant) / top| ≤ height ^ (-1510 : ℝ) := by
  obtain ⟨start, later⟩ := eventually_atTop.1 (strong_product 3022)
  filter_upwards [eventually_ge_atTop (7 : ℝ), floor_sqrt,
    tendsto_sqrt_atTop.eventually_ge_atTop start] with height high large big
  intro top enough
  have pos : 0 < height := by linarith
  have bottom := large.trans enough
  refine ((later top (big.trans bottom)).trans (reduce_power pos bottom 3022)).trans ?_
  rw [show (1 / 2 : ℝ) * (3022 : ℕ) = 1511 by norm_num,
    div_le_iff₀ (by positivity), ← rpow_add pos,
    show (-1510 : ℝ) + 1511 = 1 by norm_num, rpow_one]
  exact high

end Jacobsthal.Signed.Boundary.Linear
