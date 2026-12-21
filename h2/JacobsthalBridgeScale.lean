-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCenterPaths

@[expose] public section

open Real Filter

namespace Jacobsthal.Signed.Boundary

private theorem bridge_child {root : ℕ} (high : 100 ≤ log root) (prime : Choices root)
    (active : targetHeight root ≤ log ((root - 1) / prime.val : ℕ)) :
    0.49 * log root ≤ log ((root - 1) / prime.val : ℕ) ∧
      log ((root - 1) / prime.val : ℕ) ≤ 0.75 * log root := by
  let child := (root - 1) / prime.val
  have height : 0 < log root := by linarith only [high]
  have base : 0 < targetHeight root := rpow_pos_of_pos height _
  have rootPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg root)).mp height)
  have one : 1 < (child : ℝ) := (log_pos_iff (Nat.cast_nonneg child)).mp (base.trans_le active)
  have childPos := zero_lt_one.trans one
  obtain ⟨isPrime, above, below⟩ := mem_band.mp (Finset.mem_filter.mp prime.property).1
  have primePos : 0 < (prime.val : ℝ) := Nat.cast_pos.mpr isPrime.pos
  have lower : (child : ℝ) ≤ (root : ℝ) / prime.val :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) primePos.le)
  have upper : (root : ℝ) / prime.val ≤ child * exp 1 := by
    have next := (Nat.div_lt_iff_lt_mul isPrime.pos).mp (Nat.lt_succ_self child)
    rw [Nat.succ_eq_add_one] at next
    have cover : root ≤ (child + 1) * prime.val := by omega
    refine le_trans ((div_le_iff₀ primePos).mpr
      (by exact_mod_cast cover : (root : ℝ) ≤ (child + 1 : ℝ) * prime.val)) ?_
    linarith only [one, mul_le_mul_of_nonneg_left exp_one_gt_two.le childPos.le]
  have first := log_le_log childPos lower
  have second := log_le_log (div_pos rootPos primePos) upper
  rw [log_div rootPos.ne' primePos.ne'] at first second
  rw [log_mul childPos.ne' (exp_pos _).ne', log_exp] at second
  change 0.49 * log root ≤ log child ∧ log child ≤ 0.75 * log root
  exact ⟨by linarith only [second, below, high], by linarith only [first, above]⟩

theorem bridge_scale {coeff : ℝ} (pos : 0 < coeff) (third : coeff ≤ 1 / 3) :
    ∀ᶠ root : ℕ in atTop, ∀ prime : Choices root,
      let child := (root - 1) / prime.val
      targetHeight root ≤ log child ∧ 0.49 * log root ≤ log child ∧
        log child ≤ 0.75 * log root ∧
        relativeCut coeff (targetHeight root) child ≤ 0.15 * log root := by
  obtain ⟨threshold, small⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.98)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [first_high, log_budget_limit.eventually_ge_atTop 100,
    loglog_budget_limit.eventually_ge_atTop (2 * threshold + 10)] with root active high large prime
  let child := (root - 1) / prime.val
  obtain ⟨lower, upper⟩ := bridge_child high prime (active prime)
  refine ⟨active prime, lower, upper, ?_⟩
  have height : 0 < log root := by linarith only [high]
  have base : 0 < targetHeight root := rpow_pos_of_pos height _
  have childPos : 0 < log child := base.trans_le (active prime)
  have argument : threshold ≤ 1 + log (log child / targetHeight root) := by
    have compare : log root / 4 ≤ log child := by
      change 0.49 * log root ≤ log child at lower
      linarith only [lower, high]
    have level := log_le_log (by positivity) compare
    rw [log_div height.ne' (by norm_num)] at level
    rw [log_div childPos.ne' base.ne', targetHeight, log_rpow height]
    linarith only [large, level, log_nonneg (show 1 ≤ log root by linarith only [high]),
      log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have factor : coeff * (1 + log (log child / targetHeight root)) ^ (-0.98 : ℝ) ≤ 1 / 6 := by
    refine (mul_le_mul_of_nonneg_left (small _ argument) pos.le).trans ?_
    linarith only [third]
  unfold relativeCut
  refine (mul_le_mul factor upper childPos.le (by norm_num)).trans ?_
  linarith only [high]

end Jacobsthal.Signed.Boundary
