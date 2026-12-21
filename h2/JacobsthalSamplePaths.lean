-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRecord

@[expose] public section

open Real Filter
open scoped Classical

namespace Jacobsthal.Signed.Boundary

theorem Data.sample_paths {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
        let width := seq.width index
        ∃ paths : Samples, paths.Encodes width (seq.residue index) coeff (targetHeight width)
          (fun test => terminalMean coeff test width (seq.residue index)) ∧
        (∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
          paths.law.weight point ≤ bound * log width ^ 2 / paths.value point) ∧
        paths.law.prob (fun point =>
          ¬ Cartesian.Listed (log (log width)) (paths.last point) (paths.table point)) < epsilon := by
  obtain ⟨coeff, bound, pos, third, boundPos, models⟩ := data.signal_paths
  refine ⟨coeff, bound, pos, third, boundPos, fun seq epsilon error => ?_⟩
  filter_upwards [models seq epsilon error,
    (loglog_budget_limit.comp seq.width_limit).eventually Cartesian.eventually_ready]
    with index model ready
  obtain ⟨paths, encoded, atoms, missed⟩ := model
  refine ⟨paths, encoded, atoms, lt_of_le_of_lt (paths.law.mono ?_) missed⟩
  exact fun _ failure found => failure (Cartesian.listed ready found)

end Jacobsthal.Signed.Boundary
