-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalMoment
public import JacobsthalResolution

@[expose] public section

open Real Filter

namespace Jacobsthal.Signed.Node

theorem eventually_mesh {factor : ℝ} (positive : 0 < factor) :
    ∀ᶠ width : ℕ in atTop, ∀ bottom : ℝ,
      factor * log width / (1 + log (log width)) ^ (0.98 : ℝ) ≤ bottom →
      bottom ≤ log width / 3 → Mesh width bottom := by
  have grows : Tendsto (fun width : ℕ => log width) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually (Mertens.eventually_resolved positive)] with width condition
  intro bottom lower fits
  obtain ⟨big, accurate⟩ := condition bottom lower
  exact ⟨big, fits, accurate⟩

theorem discrete_moment {factor : ℝ} (positive : 0 < factor) :
    ∀ᶠ width : ℕ in atTop, ∀ bottom : ℝ,
      factor * log width / (1 + log (log width)) ^ (0.98 : ℝ) ≤ bottom →
      bottom ≤ log width / 3 → ∀ residue : ℕ → ℕ,
      total width bottom (root width residue)
        (fun node => (log width / node.height) ^ (1.04 : ℝ)) ≤ 200000000 ∧
      ∀ threshold : ℝ, 0 ≤ threshold → total width bottom (root width residue)
        (below width threshold) ≤ 200000000 * threshold ^ (1.04 : ℝ) := by
  filter_upwards [eventually_mesh positive] with width condition
  intro bottom lower fits residue
  have mesh := condition bottom lower fits
  exact ⟨mesh.moment residue, fun _ nonneg => mesh.tail residue nonneg⟩

end Jacobsthal.Signed.Node
