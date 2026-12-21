-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPage
public import EffectiveGap

@[expose] public section

open H2ANT.DirichletLFunctions Real

noncomputable section

namespace Jacobsthal.Page

variable {limit radius beta : ℝ} {key : Source}

theorem Marked.page_interval (marked : Marked limit radius key beta)
    (large : 2 ≤ limit) (positive : 0 < radius) {width : ℝ} (small : radius ≤ width) :
    beta ∈ Set.Icc (1 - width / log (limit + 2)) 1 := by
  obtain ⟨_, _, _, _, _, _, _, upper, inside, _⟩ := marked
  simp only [strip, Complex.ofReal_im, abs_zero, zero_add, Complex.ofReal_re] at inside
  have order := log_le_log (show 0 < limit + 2 by linarith)
    (show limit + 2 ≤ (limit + 2) * 2 by linarith)
  have lower := div_le_div₀ (positive.trans_le small).le small
    (log_pos (show 1 < limit + 2 by linarith)) order
  exact ⟨(sub_le_sub_left lower 1).trans inside, upper.le⟩

theorem Selection.zero_iff (picked : Selection limit radius key beta) {modulus : ℕ} [NeZero modulus]
    (bounded : (modulus : ℝ) ≤ limit) {chi : DirichletCharacter ℂ modulus} (nonprincipal : chi ≠ 1)
    {point : ℂ} (inside : strip limit radius point) :
    DirichletCharacter.LFunction chi point = 0 ↔ source chi = key ∧ point = (beta : ℂ) := by
  constructor
  · intro zero
    obtain ⟨same, real, _⟩ := picked.locate bounded nonprincipal inside zero
    exact ⟨same, real⟩
  · rintro ⟨rfl, rfl⟩
    rcases picked.choice with empty | present
    · exact (chi.conductor_ne_zero empty.1).elim
    · exact present.lift

theorem Selection.explicit_gap (picked : Selection limit radius key beta) (high : 0 < key.1) :
    (1 / 4096 : ℝ) / (key.1 : ℝ) ^ 2 ≤ 1 - beta := by
  rcases picked.choice with empty | marked
  · exact (high.ne' empty.1).elim
  obtain ⟨inst, large, _, _, real, nonprincipal, _, upper, _, zero⟩ := marked
  exact Effective.zero_gap large real nonprincipal upper zero

theorem universal_gap : ∃ gap : ℝ, 0 < gap ∧
    ∀ {limit radius : ℝ} {key : Source} {beta : ℝ}, Selection limit radius key beta →
      0 < key.1 → gap / (key.1 : ℝ) ^ 2 ≤ 1 - beta :=
  ⟨1 / 4096, by norm_num, fun picked => picked.explicit_gap⟩

theorem choose : ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 / 4 ∧
    ∀ limit : ℝ, 2 ≤ limit → ∃ key : Source, ∃ beta : ℝ, Selection limit radius key beta := by
  obtain ⟨wide, widePos, region⟩ := zeroFreeRegion
  obtain ⟨distance, distancePos, pair⟩ := landau_two_characters
  let width := distance / 2
  have widthPos : 0 < width := half_pos distancePos
  let radius := min wide (min width (1 / 4))
  have positive : 0 < radius := lt_min widePos (lt_min widthPos (by norm_num))
  have smaller : radius ≤ wide := min_le_left ..
  have fits : radius ≤ width := (min_le_right ..).trans (min_le_left ..)
  have small : radius ≤ 1 / 4 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨radius, positive, small, ?_⟩
  intro limit large
  have same {first second : Source} {left right : ℝ} (one : Marked limit radius first left)
      (two : Marked limit radius second right) : first = second := by
    have low := le_min (one.page_interval large positive fits).1 (two.page_interval large positive fits).1
    obtain ⟨inst₁, _, size₁, prim₁, real₁, non₁, half₁, _, _, zero₁⟩ := one
    obtain ⟨inst₂, _, size₂, prim₂, real₂, non₂, half₂, _, _, zero₂⟩ := two
    by_contra different
    have bound := pair prim₁ prim₂ real₁ real₂ non₁ non₂ different
      (by linarith only [half₁] : 0 < left) (by linarith only [half₂] : 0 < right) zero₁ zero₂
    have prod := mul_le_mul size₁ size₂ (Nat.cast_nonneg _) (by linarith only [large])
    have logs : log ((first.1 : ℝ) * second.1 + 2) ≤ 2 * log (limit + 2) := by
      rw [two_mul, ← log_mul (by linarith only [large]) (by linarith only [large])]
      exact log_le_log (by positivity) (by linarith only [prod, large])
    have compare : width / log (limit + 2) ≤ distance / log ((first.1 : ℝ) * second.1 + 2) := by
      rw [show width = distance / 2 from rfl, div_div]
      have nonneg : 0 ≤ (first.1 : ℝ) * second.1 := by positivity
      exact div_le_div_of_nonneg_left distancePos.le
        (log_pos (by linarith only [nonneg])) logs
    exact bound.not_ge ((sub_le_sub_left compare 1).trans low)
  by_cases present : ∃ key : Source, ∃ beta : ℝ, Marked limit radius key beta
  · obtain ⟨key, beta, marked⟩ := present
    refine ⟨key, beta, Or.inr marked, ?_⟩
    intro modulus inst bounded chi nonprincipal point inside zero
    obtain ⟨other, real, simple⟩ := descend large positive small smaller region bounded
      nonprincipal inside zero
    have equal : source chi = key := same other marked
    rw [equal] at other
    have exactBeta := marked.unique other positive smaller region
    exact ⟨equal, real.trans (congrArg Complex.ofReal exactBeta), simple⟩
  · refine ⟨⟨0, 1⟩, 0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro modulus inst bounded chi nonprincipal point inside zero
    exact (present ⟨_, _, (descend large positive small smaller region bounded
      nonprincipal inside zero).1⟩).elim

end Jacobsthal.Page
