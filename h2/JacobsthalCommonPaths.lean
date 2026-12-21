-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRoutes
public import JacobsthalLeastCenter
public import JacobsthalFirstMismatch

@[expose] public section

open Real Filter
open scoped Topology

namespace Jacobsthal.Signed.Boundary

theorem Data.common_paths {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∃ (paths : ℕ → Samples) (center : ℕ → ℚ),
        (∀ᶠ index in atTop, Routes coeff bound (seq.width index) (seq.residue index) (paths index) ∧
          Grid.short (seq.width index) (center index)) ∧
        Tendsto (fun index => (paths index).law.prob (fun point =>
          ¬ Grid.aligned (seq.residue index) (Grid.cutoff (seq.width index))
            ((paths index).value point) (center index))) atTop (𝓝 0) ∧
        Tendsto (fun index => firstMismatch (seq.width index) (seq.residue index) (center index))
          atTop (𝓝 0) := by
  obtain ⟨coeff, bound, pos, third, boundPos, fixed⟩ := data.fixed_routes
  refine ⟨coeff, bound, pos, third, boundPos, fun seq => ?_⟩
  obtain ⟨paths, runs, covers⟩ := fixed seq
  obtain ⟨center, short, small⟩ := choose_common covers
  refine ⟨paths, center, runs.and short, small,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_⟩
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity
  · filter_upwards [runs, seq.width_limit.eventually (first_mismatch pos third)] with index run compare
    exact compare _ _ run.history _

end Jacobsthal.Signed.Boundary
