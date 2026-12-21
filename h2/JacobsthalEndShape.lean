-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCommonPaths
public import JacobsthalH2

@[expose] public section

open Real Filter

namespace Jacobsthal.Signed.Boundary

noncomputable def endpointData (seq : Obstruction) (index : ℕ) (center : ℚ) : EndData where
  candidates := ∅
  numerator := center.num
  denominator := center.den
  low := Grid.cutoff (seq.width index)
  small := ⌊exp (10 * √(log (seq.width index)))⌋₊
  center := ⌈exp (seq.centerExponent index)⌉₊
  large := ⌈exp (55 / 100 * log (seq.width index))⌉₊
  scale := 0
  weight := fun _ => 0

private theorem ceil_exp_bound {height : ℝ} (positive : 0 ≤ height) :
    (⌈exp height⌉₊ : ℝ) ≤ exp (height + 1) := by
  rw [exp_add]
  linarith only [Nat.ceil_lt_add_one (exp_pos height).le, one_le_exp_iff.mpr positive,
    mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos height).le]

private theorem endpoint_exponent (seq : Obstruction) {delta : ℝ} (pos : 0 < delta) :
    ∀ᶠ index in atTop, seq.centerExponent index + 1 ≤ (0.5 + delta) * log (seq.width index) := by
  filter_upwards [seq.log_width_limit.eventually_gt_atTop 0,
    seq.log_width_limit.eventually_ge_atTop (2 / delta),
    seq.width_limit.eventually (loglog_square_small.eventually_le_const (half_pos pos))]
    with index high large small
  have speedBound : speed index ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < index + 1)).mpr (by simp)
  have loss := mul_le_mul_of_nonneg_right speedBound (sq_nonneg (log (log (seq.width index))))
  unfold Obstruction.centerExponent
  linarith only [loss, (div_le_iff₀ high).mp small, (div_le_iff₀ pos).mp large]

theorem endpoint_shape (seq : Obstruction) :
    ∀ᶠ index in atTop, ∀ center : ℚ, Grid.short (seq.width index) center →
      (endpointData seq index center).Parameters (seq.width index) := by
  filter_upwards [seq.log_width_limit.eventually_ge_atTop 20,
    endpoint_exponent seq (show (0 : ℝ) < 0.05 by norm_num)] with index high bound center short
  have low : center.den ≤ Grid.cutoff (seq.width index) := by
    unfold Grid.cutoff Denominator.expFloor
    apply (Nat.le_floor_iff (exp_pos _).le).mpr
    exact short.1.trans (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le
      (show 1 ≤ log (seq.width index) by linarith only [high]) (by norm_num)))
  have ordered : seq.centerExponent index ≤ 55 / 100 * log (seq.width index) := by
    linarith only [bound]
  have upper : (⌈exp (55 / 100 * log (seq.width index))⌉₊ : ℝ) ≤
      exp (60 / 100 * log (seq.width index)) := by
    refine (ceil_exp_bound (height := 55 / 100 * log (seq.width index))
      (by linarith only [high])).trans (exp_le_exp.mpr ?_)
    linarith only [high]
  refine ⟨⟨center.den_pos, low, ?_, Nat.ceil_mono (exp_le_exp.mpr ordered), ?_, upper⟩,
    center.reduced.symm, short.1, short.2, rfl, rfl, rfl⟩
  · exact Nat.ceil_pos.mpr (exp_pos (seq.centerExponent index))
  · exact Nat.le_ceil _

theorem endpoint_bound (seq : Obstruction) {delta : ℝ} (pos : 0 < delta) :
    ∀ᶠ index in atTop, ∀ prime : ℕ, prime.Prime → prime ≤ ⌈exp (seq.centerExponent index)⌉₊ →
      log prime ≤ (0.5 + delta) * log (seq.width index) := by
  filter_upwards [seq.log_width_limit.eventually_ge_atTop 0, endpoint_exponent seq pos]
    with index high bound prime isPrime fits
  have nonneg : 0 ≤ seq.centerExponent index := by
    unfold Obstruction.centerExponent
    exact add_nonneg (div_nonneg high (by norm_num)) (mul_nonneg (speed_pos index).le (sq_nonneg _))
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr isPrime.pos)).mpr
    ((Nat.cast_le.mpr fits).trans ((ceil_exp_bound nonneg).trans (exp_le_exp.mpr bound)))

end Jacobsthal.Signed.Boundary
