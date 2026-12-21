module

public import IntervalRate.Initial
public import IntervalRate.Selection
public import EffectiveCenter
public import EffectiveLayer
public import JacobsthalConcrete

@[expose] public section

/-! The centre estimate, the initial layer comparison and Dirichlet nonvanishing. -/

open Real Filter Jacobsthal Jacobsthal.Signed.Boundary

noncomputable section
namespace IntervalRate

private theorem root_estimate (hz : RealZeroFree) {m : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (high : 200000 ≤ log m) (small : log (log m)^2 / log m ≤ (1 / 1000) / τ)
    (hc : CenterAt τ m) {family : Page.Family} (hl : family.LayerAt m) (r : ℕ → ℕ) :
    τ * (m : ℝ) * log (log m)^2 / log m^2 ≤ ((rootSet m r).card : ℝ) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by have := sieve_width high; omega)
  have hL : 0 < log m := by linarith only [high]
  rw [normalized_iff hm hL]
  by_contra! few
  have ht := few.le
  obtain ⟨q, shape, hρ⟩ := hc (belowRoot m) r (log m / 2)
    (fun p hp => (mem_belowRoot.mp hp).1) le_rfl (le_add_of_nonneg_right (sq_nonneg _)) ht
  let d := fixedEndpoint m (log m / 2) q
  have hcenter : ⌈√(m : ℝ)⌉₊ ≤ d.center := by
    change ⌈√(m : ℝ)⌉₊ ≤ ⌈exp (log m / 2)⌉₊
    exact Nat.ceil_mono ((Real.log_le_iff_le_exp (Real.sqrt_pos.mpr hm)).mp
      (Real.log_sqrt hm.le).le)
  have sparse := initial_sparse high hτ small ht d shape.toGeometry hcenter hρ
  obtain ⟨present, _, tiny, _⟩ := hl d r shape sparse
  exact no_small_rate hz family high present tiny

/-- A uniform lower bound with a coefficient from the centre estimate. -/
theorem root_of_nonvanishing (hz : RealZeroFree) : RootBound := by
  obtain ⟨_, data⟩ := Linear.concrete
  obtain ⟨_, inputs⟩ := data.natural_inputs.exists
  obtain ⟨hτ, center⟩ := fixed_center inputs.1 inputs.2
  obtain ⟨family⟩ := Page.exists_family
  let τ := rootTolerance trimTolerance
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [center, family.fixed_layer, log_budget_limit.eventually_ge_atTop 200000,
    loglog_square_small.eventually_le_const
      (show (0 : ℝ) < (1 / 1000) / τ from div_pos (by norm_num) hτ)]
    with m hc hl high small
  exact root_estimate hz hτ high small hc hl

end IntervalRate
