-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter Real
open scoped Topology

namespace Jacobsthal.Obstruction

variable (seq : Obstruction)

noncomputable def centerExponent (index : ℕ) : ℝ :=
  log (seq.width index) / 2 + speed index * log (log (seq.width index)) ^ 2

theorem log_width_limit : Tendsto (fun index ↦ log (seq.width index)) atTop atTop :=
  log_budget_limit.comp seq.width_limit

theorem log_width_bounds : ∀ᶠ index in atTop,
    1 < log (seq.budget index) ∧
    19 / 10 * log (seq.budget index) ≤ log (seq.width index) ∧
    log (seq.width index) ≤ 3 * log (seq.budget index) := by
  filter_upwards [seq.budget_limit.eventually (log_budget_limit.eventually_gt_atTop 1),
    seq.budget_limit.eventually (loglog_square_small.eventually_lt_const
      (show (0 : ℝ) < 1/10 by norm_num)), seq.width_ge] with index high small increase
  have positive : 0 < (seq.budget index : ℝ) := by exact_mod_cast seq.budget_pos index
  have wide : 0 < (seq.width index : ℝ) := by exact_mod_cast (seq.budget_pos index).trans_le increase
  have speedBound : speed index ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < index + 1)).mpr (by simp)
  have loss := mul_le_mul_of_nonneg_right speedBound (sq_nonneg (log (log (seq.budget index))))
  have ratio := (div_lt_iff₀ (zero_lt_one.trans high)).mp small
  have below : lengthScale (speed index) (seq.budget index) ≤ (seq.width index : ℝ) := Nat.le_ceil _
  have above : (seq.width index : ℝ) < lengthScale (speed index) (seq.budget index) + 1 :=
    Nat.ceil_lt_add_one (by unfold lengthScale; positivity)
  rw [scale_exponential (seq.budget_pos index)] at below above
  have lower := (exp_le_exp.mp (below.trans_eq (exp_log wide).symm))
  refine ⟨high, by linarith, (log_le_iff_le_exp wide).mpr ?_⟩
  have reduced := exp_le_exp.mpr (show 2 * log (seq.budget index) -
      speed index * log (log (seq.budget index)) ^ 2 ≤ 2 * log (seq.budget index) from
    sub_le_self _ (mul_nonneg (speed_pos index).le (sq_nonneg _)))
  rw [show 3 * log (seq.budget index) = 2 * log (seq.budget index) + log (seq.budget index) by ring,
    exp_add]
  have large : (2 : ℝ) ≤ exp (log (seq.budget index)) := by
    linarith [add_one_le_exp (log (seq.budget index))]
  have squared : (1 : ℝ) ≤ exp (2 * log (seq.budget index)) :=
    one_le_exp_iff.mpr (by linarith)
  nlinarith

theorem loglog_comparison : ∀ᶠ index in atTop,
    0 ≤ log (log (seq.budget index)) ∧
    log (log (seq.budget index)) ≤ log (log (seq.width index)) ∧
    log (log (seq.width index)) ≤ log (log (seq.budget index)) + log 3 := by
  filter_upwards [seq.log_width_bounds] with index bounds
  obtain ⟨high, lower, upper⟩ := bounds
  have positive := zero_lt_one.trans high
  refine ⟨log_nonneg high.le, log_le_log positive (by linarith), ?_⟩
  rw [← log_mul positive.ne' (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
  exact log_le_log (by linarith) upper

theorem gain_limit : Tendsto (fun index ↦ seq.centerExponent index - log (seq.budget index))
    atTop atTop := by
  have growth := (seq.savings_limit.atTop_mul_atTop₀
    (loglog_budget_limit.comp seq.budget_limit)).atTop_div_const (show (0 : ℝ) < 2 by norm_num)
  refine tendsto_atTop_mono' _ ?_ growth
  filter_upwards [seq.loglog_comparison, seq.width_ge] with index compare larger
  have square := pow_le_pow_left₀ compare.1 compare.2.1 2
  have paid := mul_le_mul_of_nonneg_left square (speed_pos index).le
  have below : lengthScale (speed index) (seq.budget index) ≤ (seq.width index : ℝ) := Nat.le_ceil _
  rw [scale_exponential (seq.budget_pos index)] at below
  have positive : 0 < (seq.width index : ℝ) := by exact_mod_cast (seq.budget_pos index).trans_le larger
  have lower := exp_le_exp.mp (below.trans_eq (exp_log positive).symm)
  change speed index * log (log (seq.budget index)) * log (log (seq.budget index)) / 2 ≤ _
  unfold centerExponent
  nlinarith

theorem center_ratio {center : ℕ → ℕ} (enough : ∀ᶠ index in atTop,
    exp (seq.centerExponent index) / 2 ≤ (center index : ℝ)) :
    Tendsto (fun index ↦ ((seq.primes index).card : ℝ) / center index) atTop (𝓝 0) := by
  have small := (tendsto_exp_neg_atTop_nhds_zero.comp seq.gain_limit).const_mul (2 : ℝ)
  rw [mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [enough] with index bound
  have positive : 0 < (seq.budget index : ℝ) := by exact_mod_cast seq.budget_pos index
  change _ ≤ 2 * exp (-(seq.centerExponent index - log (seq.budget index)))
  rw [neg_sub, exp_sub, exp_log positive]
  refine (div_le_div₀ positive.le (by exact_mod_cast seq.size index : ((seq.primes index).card : ℝ) ≤
    seq.budget index) (by positivity) bound).trans ?_
  exact le_of_eq (by ring)

theorem large_ratio {large : ℕ → ℕ} {scale : ℕ → ℝ}
    (threshold : ∀ᶠ index in atTop, exp (55 / 100 * log (seq.width index)) ≤ (large index : ℝ))
    (mass : ∀ᶠ index in atTop, exp (99 / 100 * log (seq.width index)) ≤ scale index) :
    Tendsto (fun index ↦ ((seq.primes index).card : ℝ) *
      ((seq.width index : ℝ) / large index + 1) / scale index) atTop (𝓝 0) := by
  have small := (tendsto_exp_neg_atTop_nhds_zero.comp (seq.log_width_limit.atTop_div_const
    (show (0 : ℝ) < 100 by norm_num))).const_mul (2 : ℝ)
  rw [mul_zero] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
  · filter_upwards [mass] with index strong
    have := (exp_pos _).trans_le strong
    positivity
  filter_upwards [seq.log_width_bounds, threshold, mass, seq.width_ge] with index logs big strong larger
  have budgetPos : 0 < (seq.budget index : ℝ) := by exact_mod_cast seq.budget_pos index
  have widthPos : 0 < (seq.width index : ℝ) := by exact_mod_cast (seq.budget_pos index).trans_le larger
  have nonneg : 0 ≤ log (seq.width index) := by linarith [logs.1, logs.2.1]
  have primeBound : ((seq.primes index).card : ℝ) ≤ exp (53 / 100 * log (seq.width index)) := by
    refine le_trans (by exact_mod_cast seq.size index : ((seq.primes index).card : ℝ) ≤ seq.budget index) ?_
    exact (log_le_iff_le_exp budgetPos).mp (by linarith [logs.1, logs.2.1])
  have term : (seq.width index : ℝ) / large index + 1 ≤ 2 * exp (45 / 100 * log (seq.width index)) := by
    have fraction := div_le_div_of_nonneg_left widthPos.le (exp_pos _) big
    have rewrite : (seq.width index : ℝ) / exp (55 / 100 * log (seq.width index)) =
        exp (45 / 100 * log (seq.width index)) := by
      rw [show 45 / 100 * log (seq.width index) = log (seq.width index) -
        55 / 100 * log (seq.width index) by ring, exp_sub, exp_log widthPos]
    rw [rewrite] at fraction
    linarith [one_le_exp_iff.mpr (show 0 ≤ 45 / 100 * log (seq.width index) by positivity)]
  have numerator := mul_le_mul primeBound term (by positivity) (exp_pos _).le
  change _ ≤ 2 * exp (-(log (seq.width index) / 100))
  refine (div_le_div₀ (by positivity) numerator (exp_pos _) strong).trans ?_
  rw [mul_left_comm, mul_div_assoc, ← exp_add, ← exp_sub]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact exp_le_exp.mpr (by linarith)

end Jacobsthal.Obstruction
