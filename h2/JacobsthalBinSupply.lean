-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSignalPaths

@[expose] public section

open Finset Real

namespace Jacobsthal.Cartesian

noncomputable def gap : ℝ := 8 * Mertens.constant + 8

noncomputable def bin (base : ℝ) := Mertens.through (base + gap) \ Mertens.through base

theorem gap_large : 8 ≤ gap := by
  unfold gap
  linarith only [Mertens.constant_nonneg]

theorem mem_bin {base : ℝ} {prime : ℕ} :
    prime ∈ bin base ↔ prime.Prime ∧ base < log prime ∧ log prime ≤ base + gap := by
  rw [bin, mem_sdiff, Mertens.through_mem, Mertens.through_mem]
  constructor
  · rintro ⟨⟨isPrime, below⟩, outside⟩
    exact ⟨isPrime, lt_of_not_ge fun early => outside ⟨isPrime, early⟩, below⟩
  · rintro ⟨isPrime, above, below⟩
    exact ⟨⟨isPrime, below⟩, fun early => above.not_ge early.2⟩

theorem bin_capacity {base : ℝ} (large : gap ≤ base) :
    exp base / base ≤ ((bin base).card : ℝ) := by
  have wide := gap_large
  have positive : 0 < base := by linarith
  have ordered : base ≤ base + gap := by linarith
  have endPos := positive.trans_le ordered
  have nested : Mertens.through base ⊆ Mertens.through (base + gap) := by
    intro prime member
    obtain ⟨isPrime, below⟩ := Mertens.through_mem.mp member
    exact Mertens.through_mem.mpr ⟨isPrime, below.trans ordered⟩
  have start := (abs_le.mp (Mertens.cumulative (bound := base) (by linarith))).2
  have finish := (abs_le.mp (Mertens.cumulative (bound := base + gap) (by linarith))).1
  rw [← sum_sdiff nested] at finish
  have step := log_le_sub_one_of_pos (div_pos positive endPos)
  rw [log_div positive.ne' endPos.ne', div_sub_one endPos.ne',
    show base - (base + gap) = -gap by ring, neg_div] at step
  have relax := div_le_div_of_nonneg_left Mertens.constant_nonneg positive ordered
  have reserve : 1 / base + Mertens.constant / base + Mertens.constant / base ≤
      gap / (base + gap) := by
    rw [← add_div, ← add_div]
    calc
      _ ≤ (gap / 2) / base := by
        apply div_le_div_of_nonneg_right _ positive.le
        unfold gap
        linarith only [Mertens.constant_nonneg]
      _ = gap / (2 * base) := by rw [div_mul_eq_div_div]
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) endPos (by linarith)
  have mass : 1 / base ≤ ∑ prime ∈ bin base, 1 / (prime : ℝ) := by
    unfold bin
    linarith only [start, finish, step, relax, reserve]
  have compare : 1 / base ≤ (bin base).card / exp base := by
    refine mass.trans ?_
    rw [← mul_one_div ((bin base).card : ℝ) (exp base), ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun prime member => ?_
    obtain ⟨isPrime, above, _⟩ := mem_bin.mp member
    exact div_le_div_of_nonneg_left zero_le_one (exp_pos _)
      ((le_log_iff_exp_le (Nat.cast_pos.mpr isPrime.pos)).mp above.le)
  rw [div_le_div_iff₀ positive (exp_pos _), one_mul] at compare
  exact (div_le_iff₀ positive).mpr compare

end Jacobsthal.Cartesian
