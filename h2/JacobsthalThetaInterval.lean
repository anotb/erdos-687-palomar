-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import H2ANT.PrimeDistribution.PrimeNumberTheorem

@[expose] public section

open Real Finset Filter MeasureTheory
open H2ANT.AnalyticTools.Summation H2ANT.PrimeDistribution

noncomputable section

namespace Jacobsthal.Signed.Boundary.Linear

private def thetaKernel (point : ℝ) := (log point + 1) / (point * log point) ^ 2

private theorem theta_weight_deriv {point : ℝ} (high : 1 < point) :
    HasDerivAt (fun value : ℝ => (value * log value)⁻¹) (-thetaKernel point) point := by
  have nonzero := (zero_lt_one.trans high).ne'
  have slope : HasDerivAt (fun value : ℝ => (value * log value)⁻¹)
      (-(1 * log point + point * point⁻¹) / (point * log point) ^ 2) point :=
    ((hasDerivAt_id point).mul (Real.hasDerivAt_log nonzero)).inv
      (mul_ne_zero nonzero (log_pos high).ne')
  rw [one_mul, mul_inv_cancel₀ nonzero, neg_div] at slope
  exact slope

private theorem theta_kernel_continuous {left right : ℝ} (large : 1 < left) :
    ContinuousOn thetaKernel (Set.Icc left right) := by
  have regular : ContinuousOn log (Set.Icc left right) := fun _ member =>
    (Real.continuousAt_log (zero_lt_one.trans (large.trans_le member.1)).ne').continuousWithinAt
  refine (regular.add continuousOn_const).div (((continuousOn_id' _).mul regular).pow 2) ?_
  intro point member
  have high := large.trans_le member.1
  exact pow_ne_zero 2 (mul_ne_zero (zero_lt_one.trans high).ne' (log_pos high).ne')

private theorem theta_sum {left right : ℝ} (large : 1 < left) (ordered : left ≤ right) :
    (∑ prime ∈ Ioc ⌊left⌋₊ ⌊right⌋₊ with Nat.Prime prime, 1 / (prime : ℝ)) =
      Chebyshev.theta right / (right * log right) - Chebyshev.theta left / (left * log left) +
        ∫ point in left..right, Chebyshev.theta point * thetaKernel point := by
  let weight (prime : ℕ) := if prime.Prime then log prime else 0
  have cumulative (point : ℝ) :
      (∑ prime ∈ Icc 1 ⌊point⌋₊, weight prime) = Chebyshev.theta point := by
    rw [H2ANT.PrimeDistribution.theta_eq_sum_Icc, sum_filter]
  have abel := abel_summation_Ioc_one weight (f := fun value : ℝ => (value * log value)⁻¹)
    (zero_le_one.trans large.le) ordered
    (fun _ member => (theta_weight_deriv (large.trans_le member.1)).differentiableAt)
    ((theta_kernel_continuous large).neg.congr fun _ member =>
      (theta_weight_deriv (large.trans_le member.1)).deriv)
  simp only [cumulative] at abel
  have signed :
      (∫ point in left..right, Chebyshev.theta point *
        deriv (fun value : ℝ => (value * log value)⁻¹) point) =
      -(∫ point in left..right, Chebyshev.theta point * thetaKernel point) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro point member
    rw [Set.uIcc_of_le ordered] at member
    dsimp only
    rw [(theta_weight_deriv (large.trans_le member.1)).deriv, mul_neg]
  rw [signed, sub_neg_eq_add] at abel
  refine Eq.trans ?_ (abel.trans (by simp only [div_eq_mul_inv]))
  rw [sum_filter]
  refine sum_congr rfl fun prime _ => ?_
  by_cases isPrime : prime.Prime
  · have positive : 1 < (prime : ℝ) := by exact_mod_cast isPrime.one_lt
    have nonzero := (log_pos positive).ne'
    simp only [weight, ite_eq_left isPrime]
    field_simp
  · simp [weight, isPrime]

private theorem theta_main {left right : ℝ} (large : 1 < left) (ordered : left ≤ right) :
    (∫ point in left..right, point * thetaKernel point) =
      log (log right) - log (log left) + ((log left)⁻¹ - (log right)⁻¹) := by
  have high (point : ℝ) (member : point ∈ Set.uIcc left right) : 1 < point := by
    rw [Set.uIcc_of_le ordered] at member
    exact large.trans_le member.1
  have regular : ContinuousOn log (Set.uIcc left right) := fun point member =>
    (Real.continuousAt_log (zero_lt_one.trans (high point member)).ne').continuousWithinAt
  have inverse : ContinuousOn (fun point : ℝ => point⁻¹) (Set.uIcc left right) :=
    (continuousOn_id' _).inv₀ fun point member => (zero_lt_one.trans (high point member)).ne'
  have first : ContinuousOn (fun point : ℝ => point⁻¹ / log point) (Set.uIcc left right) :=
    inverse.div regular fun point member => (log_pos (high point member)).ne'
  have second : ContinuousOn (fun point : ℝ => point⁻¹ / log point ^ 2) (Set.uIcc left right) :=
    inverse.div (regular.pow 2) fun point member =>
    pow_ne_zero 2 (log_pos (high point member)).ne'
  rw [← integral_inv_div_log large (large.trans_le ordered),
    ← integral_inv_div_log_sq large (large.trans_le ordered),
    ← intervalIntegral.integral_add first.intervalIntegrable second.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro point member
  have positive := zero_lt_one.trans (high point member)
  have logPos := log_pos (high point member)
  unfold thetaKernel
  field_simp

theorem theta_abel {left right : ℝ} (large : 1 < left) (ordered : left ≤ right) :
    (∑ prime ∈ Ioc ⌊left⌋₊ ⌊right⌋₊ with Nat.Prime prime, 1 / (prime : ℝ)) -
      (log (log right) - log (log left)) =
    (Chebyshev.theta right - right) / (right * log right) -
      (Chebyshev.theta left - left) / (left * log left) +
      ∫ point in left..right,
        (Chebyshev.theta point - point) * ((log point + 1) / (point * log point) ^ 2) := by
  have regular : ContinuousOn thetaKernel (Set.uIcc left right) := by
    rw [Set.uIcc_of_le ordered]
    exact theta_kernel_continuous large
  have first : IntervalIntegrable (fun point => Chebyshev.theta point * thetaKernel point)
      volume left right := Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn regular
  have second : IntervalIntegrable (fun point => point * thetaKernel point) volume left right :=
    ((continuousOn_id' _).mul regular).intervalIntegrable
  have difference :
      (∫ point in left..right,
        (Chebyshev.theta point - point) * ((log point + 1) / (point * log point) ^ 2)) =
      (∫ point in left..right, Chebyshev.theta point * thetaKernel point) -
        ∫ point in left..right, point * thetaKernel point := by
    rw [← intervalIntegral.integral_sub first second]
    exact intervalIntegral.integral_congr fun point _ => sub_mul _ _ _
  have cancel (point : ℝ) (high : 1 < point) : point / (point * log point) = (log point)⁻¹ := by
    rw [← div_div, div_self (zero_lt_one.trans high).ne', one_div]
  rw [theta_sum large ordered, difference, theta_main large ordered, sub_div, sub_div,
    cancel right (large.trans_le ordered), cancel left large]
  ring

theorem theta_log_power (power : ℕ) : ∀ᶠ point : ℝ in atTop,
    |Chebyshev.theta point - point| ≤ point / log point ^ power := by
  obtain ⟨constant, positive, rate, ratePos, estimate⟩ := abs_theta_sub_id_le_exp
  have small := (isLittleO_pow_exp_pos_mul_atTop (2 * power) ratePos).def
    (one_div_pos.mpr positive)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually small] with point large decay
  have pointPos : 0 < point := by linarith only [large]
  have logPos := log_pos (one_lt_two.trans_le large)
  change ‖√(log point) ^ (2 * power)‖ ≤ 1 / constant * ‖exp (rate * √(log point))‖ at decay
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos (exp_pos _),
    pow_mul, Real.sq_sqrt logPos.le, one_div, ← div_eq_inv_mul, le_div_iff₀ positive] at decay
  refine (estimate point large).trans ?_
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  exact (show constant * point * log point ^ power =
    point * (log point ^ power * constant) by ring).trans_le
    (mul_le_mul_of_nonneg_left decay pointPos.le)

private theorem theta_charges {power : ℕ} {left point : ℝ} (large : 1 < left)
    (level : 1 ≤ log left) (ordered : left ≤ point)
    (strong : |Chebyshev.theta point - point| ≤ point / log point ^ (power + 1)) :
    |(Chebyshev.theta point - point) / (point * log point)| ≤ 1 / log left ^ power ∧
    |(Chebyshev.theta point - point) * ((log point + 1) / (point * log point) ^ 2)| ≤
      (2 / log left ^ power) * (point⁻¹ / log point ^ 2) := by
  have positive := zero_lt_one.trans large
  have pointPos := positive.trans_le ordered
  have logPos := log_pos large
  have grows := log_le_log positive ordered
  have high := level.trans grows
  have logPoint := zero_lt_one.trans_le high
  have bound : |Chebyshev.theta point - point| ≤ point / (log left ^ power * log point) := by
    refine strong.trans (div_le_div_of_nonneg_left pointPos.le (by positivity) ?_)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ logPos.le grows _) logPoint.le
  constructor
  · rw [abs_div, abs_of_pos (mul_pos pointPos logPoint)]
    refine (div_le_div_of_nonneg_right bound (by positivity)).trans ?_
    calc
      _ = (1 / log left ^ power) / log point ^ 2 := by field_simp
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ high)
  · rw [abs_mul, abs_of_pos (by positivity : 0 < (log point + 1) / (point * log point) ^ 2)]
    have kernel := div_le_div_of_nonneg_right
      (show log point + 1 ≤ 2 * log point by linarith only [high]) (sq_nonneg (point * log point))
    refine (mul_le_mul bound kernel (by positivity) (by positivity)).trans_eq ?_
    field_simp

theorem theta_interval (power : ℕ) : ∀ᶠ left : ℝ in atTop, ∀ right : ℝ, left ≤ right →
    |(∑ prime ∈ Ioc ⌊left⌋₊ ⌊right⌋₊ with Nat.Prime prime, 1 / (prime : ℝ)) -
      (log (log right) - log (log left))| ≤ 4 / log left ^ power := by
  obtain ⟨threshold, strong⟩ := eventually_atTop.mp (theta_log_power (power + 1))
  filter_upwards [eventually_ge_atTop threshold, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with left start large level right ordered
  have charge (point : ℝ) (inside : left ≤ point) :=
    theta_charges large level inside (strong point (start.trans inside))
  have high (point : ℝ) (member : point ∈ Set.uIcc left right) : 1 < point := by
    rw [Set.uIcc_of_le ordered] at member
    exact large.trans_le member.1
  have regular : ContinuousOn log (Set.uIcc left right) := fun point member =>
    (Real.continuousAt_log (zero_lt_one.trans (high point member)).ne').continuousWithinAt
  have inverse : ContinuousOn (fun point : ℝ => point⁻¹) (Set.uIcc left right) :=
    (continuousOn_id' _).inv₀ fun point member => (zero_lt_one.trans (high point member)).ne'
  have integral : IntervalIntegrable (fun point => point⁻¹ / log point ^ 2) volume left right :=
    (inverse.div (regular.pow 2) fun point member =>
      pow_ne_zero 2 (log_pos (high point member)).ne').intervalIntegrable
  have logPos := log_pos large
  have major :
      |∫ point in left..right,
        (Chebyshev.theta point - point) * ((log point + 1) / (point * log point) ^ 2)| ≤
      2 / log left ^ power := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ordered ?_
      (integral.const_mul (2 / log left ^ power))).trans ?_
    · refine Eventually.of_forall fun point member => ?_
      rw [Real.norm_eq_abs]
      exact (charge point member.1.le).2
    · rw [intervalIntegral.integral_const_mul, integral_inv_div_log_sq large (large.trans_le ordered)]
      refine mul_le_of_le_one_right (by positivity) ?_
      exact (sub_le_self _ (inv_nonneg.mpr (log_pos (large.trans_le ordered)).le)).trans
        (inv_le_one_of_one_le₀ level)
  rw [theta_abel large ordered]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) major).trans ?_)
  exact (add_le_add (add_le_add (charge right ordered).1 (charge left le_rfl).1)
    le_rfl).trans_eq (by ring)

end Jacobsthal.Signed.Boundary.Linear
