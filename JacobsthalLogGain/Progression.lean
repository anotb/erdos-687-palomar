/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.ShortBoard
public import OAI.NumberTheory.Jacobsthal.Estimates.SquarefreeHarmonic

@[expose] public section

namespace LogGain.ProgressionBridge
open OAI.Erdos970.NumberTheoryLean

/-- Identify the short board with the released upper sieve, including both endpoints. -/
theorem released_short_board_bound : ShortBoardEstimate := by
  intro T z a hT
  have hsets : shortBoard T z a = LargePrimeDeletion.cutoffSurvivors T z a := by
    ext j
    simp only [mem_shortBoard, Finset.mem_range, LargePrimeDeletion.mem_cutoffSurvivors]
    constructor
    · rintro ⟨hj, ha⟩
      exact ⟨hj, fun p hp hle => ha p (by omega) hp⟩
    · rintro ⟨hj, ha⟩
      exact ⟨hj, fun p hlt hp => ha p hp (by omega)⟩
  rw [hsets]
  exact SquarefreeHarmonic.cutoffSurvivors_le_uniform_log T z a hT

theorem progression_estimate : LogGain.ProgressionEstimate :=
  progression_of_short_board released_short_board_bound

open Filter

theorem padded_progression_estimate :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ z : ℝ in atTop, ∀ X : ℝ, z ≤ X → X ≤ z*Real.log z →
      ∀ (a : ℕ → ℕ) (p : ℕ), p.Prime → X < (p : ℝ) →
      ((hits (survivors ⌊z⌋₊ (lengthAt z) a) a p).card : ℝ) ≤
        (A * ((lengthAt z : ℝ) / Real.log z)) * X⁻¹ := by
  obtain ⟨A,hA,h⟩ := padded_of_short_board released_short_board_bound
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with z hz
  intro X hzx hX a p hp hXp
  exact hz X hzx hX a p hp (hzx.trans_lt hXp) hXp.le

end LogGain.ProgressionBridge
