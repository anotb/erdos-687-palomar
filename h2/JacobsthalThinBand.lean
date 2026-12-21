-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCommonPaths

@[expose] public section

open Real Filter
open scoped Topology

namespace Jacobsthal.Signed.Boundary

private theorem narrow_band {delta left right : ℝ} (pos : 0 < delta) (small : delta < 0.01)
    (low : 0.25 - delta ≤ left) (gap : right - left = delta) :
    ∀ᶠ width : ℕ in atTop, ∀ primes : Finset ℕ,
      (∀ prime ∈ primes, Nat.Prime prime ∧
        left * log width ≤ log prime ∧ log prime ≤ right * log width) →
      (∑ prime ∈ primes, 1 / (prime : ℝ)) ≤ 10 * delta := by
  have start : 0.2 ≤ left := by linarith only [small, low]
  have leftPos : 0 < left := by linarith only [start]
  have ordered : left < right := by linarith only [gap, pos]
  have rightPos := leftPos.trans ordered
  have main : log right - log left ≤ 5 * delta := by
    have ratio := log_le_sub_one_of_pos (div_pos rightPos leftPos)
    rw [log_div rightPos.ne' leftPos.ne'] at ratio
    refine ratio.trans (sub_le_iff_le_add.mpr ((div_le_iff₀ leftPos).mpr ?_))
    linarith only [gap, mul_le_mul_of_nonneg_left start pos.le]
  have grows : Tendsto (fun width : ℕ => left * log width) atTop atTop :=
    log_budget_limit.const_mul_atTop leftPos
  have vanishes : Tendsto (fun width : ℕ => Mertens.allowance (left * log width)) atTop (𝓝 0) := by
    unfold Mertens.allowance
    exact tendsto_const_nhds.div_atTop grows
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, grows.eventually_ge_atTop 16,
    vanishes.eventually_le_const (show 0 < 5 * delta by positivity)]
    with width positive large tiny primes support
  have estimate := Mertens.primes_in_slab large (by linarith only [large])
    (mul_le_mul_of_nonneg_right ordered.le positive.le) support
  rw [log_mul rightPos.ne' positive.ne', log_mul leftPos.ne' positive.ne'] at estimate
  linarith only [estimate, main, tiny]

theorem thin_band {delta : ℝ} (pos : 0 < delta) (small : delta < 0.01) :
    ∀ᶠ width : ℕ in atTop, ∀ primes : Finset ℕ,
      (∀ prime ∈ primes, Nat.Prime prime ∧
        (0.25 - delta) * log width ≤ log prime ∧ log prime ≤ 0.25 * log width) →
      (∑ prime ∈ primes, 1 / (prime : ℝ)) ≤ 10 * delta :=
  narrow_band pos small le_rfl (by ring)

theorem upper_band {delta : ℝ} (pos : 0 < delta) (small : delta < 0.01) :
    ∀ᶠ width : ℕ in atTop, ∀ primes : Finset ℕ,
      (∀ prime ∈ primes, Nat.Prime prime ∧
        0.5 * log width ≤ log prime ∧ log prime ≤ (0.5 + delta) * log width) →
      (∑ prime ∈ primes, 1 / (prime : ℝ)) ≤ 10 * delta :=
  narrow_band pos small (by linarith only [pos]) (by ring)

end Jacobsthal.Signed.Boundary
