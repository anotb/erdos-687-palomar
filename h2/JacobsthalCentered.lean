-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalReplace
public import JacobsthalCopyScale

@[expose] public section

open Finset Real

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary Spectrum

theorem centered_average {slots picks : ℕ} (points : Finset ℕ) (coord : ℕ → ℕ)
    (rows : Lists.Choice slots picks → ℕ → ℝ) (prime candidate : ℕ) :
    centered points coord (Lists.Draw.average rows) prime candidate =
      (∑ choice, centered points coord (rows choice) prime candidate) / (picks : ℝ) ^ slots := by
  have average_sum (indices : Finset ℕ) :
      (∑ point ∈ indices, Lists.Draw.average rows point) =
        (∑ choice, ∑ point ∈ indices, rows choice point) / (picks : ℝ) ^ slots := by
    unfold Lists.Draw.average
    rw [← sum_div, sum_comm]
  unfold centered classSum
  rw [average_sum, average_sum, sum_sub_distrib, ← sum_div, sub_div, div_right_comm]

variable {chosen : Finset ℕ} {ell : ℝ} {width start origin prime : ℕ} {table : ℕ → ℕ}
  {group : GroupKey (depth ell)} {draw : Lists.Draw (depth ell) (samples ell)}

theorem replace_average (eligible : Extension ell (log width) (log start) chosen)
    (large : 10 ^ 24 ≤ ell) (high : ell ^ 2 ≤ log start) (inside : origin < group.1)
    (labels : ∀ other ∈ group.1.primeFactors, origin % other = table other % other)
    (member : prime ∈ block start) (candidate : ℕ) :
    score chosen ell width start table group draw prime candidate -
      centered (range (lengthOf width origin group.1)) (along origin group.1 prime)
        (Lists.Draw.average (sampleRow chosen ell width start table group draw origin)) prime candidate ≤
      1 / (2 * exp (gain ell / 20) ^ 24) := by
  have count : (Fintype.card (Lists.Choice (depth ell) (samples ell)) : ℝ) =
      (samples ell : ℝ) ^ depth ell := by simp [Lists.Choice]
  have pos := sample_pos (ell := ell) (by linarith)
  rw [score, centered_average, ← sub_div, ← sum_sub_distrib, div_le_iff₀ (by positivity),
    mul_comm, ← count, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun choice _ => ?_
  exact (le_abs_self _).trans ((replace_row eligible large inside labels choice candidate).trans
    (replace_small large high (mem_block.mp member).1))

end Jacobsthal.Cartesian
