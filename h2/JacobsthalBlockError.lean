-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBonferroniError
public import JacobsthalLocalTail
public import JacobsthalPageBound
public import JacobsthalPageDecay
public import JacobsthalUnweight
public import JacobsthalZeroMass

@[expose] public section

open Real Finset Filter
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def flatError (width : ℕ) := exp (-(log width ^ (0.3 : ℝ)))

def tailError (width : ℕ) := exp (-0.1 * log width ^ (0.06 : ℝ))

variable (family : Family)

theorem Family.low_order_error : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ),
    data.Parameters width → value ∈ (law data width residue).samples →
    2 * (∑ part ∈ smallParts (active data width residue value) width,
      |actual data width residue side value part - family.piece data width residue side value part|) ≤
      (width : ℝ) * flatError width := by
  obtain ⟨speed, constant, speedPos, pos, estimate⟩ := family.local_estimate
  filter_upwards [windows, estimate, analytic_decay speedPos pos] with width window price small
  intro data residue side value shape member
  have count := (window.count data residue value shape).1
  have nonneg : 0 ≤ constant * remainder speed (cap width) :=
    mul_nonneg pos.le (mul_nonneg ((exp_pos _).le.trans window.size) (exp_pos _).le)
  refine le_trans ?_ small
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (price data residue side value shape member)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right count nonneg]

theorem Family.high_order_error : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ),
    data.Parameters width → value ∈ (law data width residue).samples →
    2 * (∑ part ∈ (active data width residue value).powerset with cutOrder width ≤ part.card,
      |family.piece data width residue side value part|) ≤
      (width : ℝ) / value * tailError width := by
  filter_upwards [windows, massTail_small, scalar_decay] with width window small scalar
  intro data residue side value shape member
  have positive := shape.denominator_pos
  have left := (window.edges shape side (Nat.pos_of_ne_zero (mem_filter.mp member).2.1)).1
  have tail := (local_tail (value := value) (residue := residue) (width := width)
    family positive (cutOrder width)).trans (small data residue value shape)
  have charge := mul_le_mul_of_nonneg_left tail (span_nonneg data width side value)
  have size : span data width side value ≤ (width : ℝ) / value * exp (log width ^ (0.04 : ℝ)) := by
    refine (span_le ..).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left shape.height (by positivity)
  have bill := mul_le_mul_of_nonneg_right size (exp_pos (-0.2 * log width ^ (0.06 : ℝ))).le
  have final := mul_le_mul_of_nonneg_left scalar (by positivity : (0 : ℝ) ≤ (width : ℝ) / value)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun part listed =>
    family.piece_bound positive shape.reduced member (mem_powerset.mp (mem_filter.mp listed).1)
      left) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [← mul_sum, tailError]
  linarith only [charge, bill, final]

theorem Family.weighted_error : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ),
    data.Parameters width → value ∈ (law data width residue).samples →
      |blockWeight data width residue side value - family.full data width residue side value| ≤
        (width : ℝ) * flatError width + (width : ℝ) / value * tailError width := by
  filter_upwards [windows, family.low_order_error, family.high_order_error]
    with width window low high
  intro data residue side value shape member
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  by_cases zero : (law data width residue).mass value = 0
  · rw [blockWeight, zero_mass_block params member zero, sum_empty, full, zero, zero_mul,
      zero_div, zero_mul, sub_zero, abs_zero]
    unfold tailError flatError
    positivity
  have trunc := weighted_block side params (window.low_le shape) member (logWeight width)
    (logWeight_nonneg width) window.order
  have bound := truncated_error (active data width residue value) (cutOrder width)
    (actual data width residue side value) (family.piece data width residue side value)
    (blockWeight data width residue side value) trunc
  rw [family.full_sum side shape.denominator_pos shape.reduced member zero] at bound
  exact bound.trans (add_le_add (low data residue side value shape member)
    (high data residue side value shape member))

end Jacobsthal.Page
