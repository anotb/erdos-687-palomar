-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSignal

@[expose] public section

open Real Filter Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

theorem Data.signal_paths {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff bound : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 0 < bound ∧
      ∀ seq : Obstruction, ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
        let width := seq.width index
        ∃ paths : Samples, paths.Encodes width (seq.residue index) coeff (targetHeight width)
          (fun test => terminalMean coeff test width (seq.residue index)) ∧
        (∀ point, (width : ℝ) ^ (0.9 : ℝ) ≤ paths.value point ∧
          paths.law.weight point ≤ bound * log width ^ 2 / paths.value point) ∧
        paths.law.prob (fun point =>
          ¬ Square.Extracted (log (log width)) (paths.last point) (paths.table point)) < epsilon := by
  obtain ⟨coeff, bound, pos, third, boundPos, models⟩ := data.profitable_paths
  refine ⟨coeff, bound, pos, third, boundPos, fun seq epsilon error => ?_⟩
  have big := loglog_budget_limit.comp seq.width_limit
  filter_upwards [models seq epsilon error, big.eventually_ge_atTop (10 ^ 24),
    big.eventually_ge_atTop (Erdos970.Mertens.M + Mertens.constant),
    (log_budget_limit.comp seq.width_limit).eventually_ge_atTop 1,
    (targetHeight_grows.comp seq.width_limit).eventually_ge_atTop (4000 / coeff)]
    with index model large wide tall room
  obtain ⟨paths, encoded, atoms, missed⟩ := model
  refine ⟨paths, encoded, atoms, lt_of_le_of_lt (paths.law.mono ?_) missed⟩
  intro point failure profit
  apply failure
  have height := (encoded.window point).1
  change 4000 / coeff ≤ targetHeight (seq.width index) at room
  exact Square.extract large wide tall (by linarith [(div_le_iff₀ pos).mp room])
    ((Nat.le_mul_of_pos_left _ (encoded.positive point)).trans (encoded.size point).1) profit

end Jacobsthal.Signed.Boundary
