module

public import JacobsthalScales
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Numerical comparisons at the two scales m/log m and m/log² m. -/

open Filter Real Jacobsthal

namespace IntervalRate

theorem normalized_iff {m : ℕ} (hm : 0 < (m : ℝ)) (hL : 0 < log m) (τ x : ℝ) :
    τ * (m : ℝ) * log (log m)^2 / log m^2 ≤ x ↔
      τ * log (log m)^2 ≤ x * log m^2 / m := by
  rw [div_le_iff₀ (sq_pos_of_pos hL), le_div_iff₀ hm]
  ring_nf

/-- A count below the desired threshold has negligible size on the layer scale. -/
theorem small_count {m : ℕ} {τ x : ℝ} (hm : 0 < (m : ℝ)) (hL : 0 < log m)
    (hτ : 0 < τ) (small : log (log m)^2 / log m ≤ (1 / 1000) / τ)
    (ht : x * log m^2 / m ≤ τ * log (log m)^2) :
    x / ((m : ℝ) / log m) ≤ 1 / 1000 := calc
  _ = x * log m^2 / m / log m := by field_simp
  _ ≤ τ * log (log m)^2 / log m := div_le_div_of_nonneg_right ht hL.le
  _ ≤ _ := by
    rw [mul_div_assoc, mul_comm]
    exact (le_div_iff₀ hτ).mp small

/-- Choose the new coefficient small enough that the cost of increasing the
cutoff plus the requested survivors is covered by the old coefficient. -/
theorem extra_band_budget {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      log m / 2 + δ * log (log m)^2 ≤ 60 / 100 * log m ∧
      δ * log (log m)^2 + 60 * ((δ * log (log m)^2 + 2) * (log 4 * exp 1)) ≤
        τ * log (log m)^2 := by
  let a := 60 * (log 4 * exp 1)
  have ha : 0 < a := by unfold a; positivity
  let δ := min 1 (τ / (1 + 2 * a))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hbudget : δ * (1 + 2 * a) ≤ τ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hlarge : Tendsto (fun m : ℕ => log (log m)^2) atTop atTop := by
    simpa only [sq] using loglog_budget_limit.atTop_mul_atTop₀ loglog_budget_limit
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [log_budget_limit.eventually_gt_atTop 0, hlarge.eventually_ge_atTop (2 / δ),
    loglog_square_small.eventually_le_const (show (0 : ℝ) < 1 / 10 by norm_num)]
    with m hL big small
  constructor
  · linarith only [(div_le_iff₀ hL).mp small, mul_le_of_le_one_left
      (sq_nonneg (log (log m))) hδ1]
  · have cost := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (log (log m)))
    have extra := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp big) ha.le
    unfold a at cost extra
    linarith only [cost, extra]

end IntervalRate
