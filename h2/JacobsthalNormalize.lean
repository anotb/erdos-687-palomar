-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalMiddle
public import JacobsthalAllowance

@[expose] public section

open Real Filter Finset
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Page

def charge (width value : ℕ) := 2 * flatError width + (value : ℝ)⁻¹ * tailError width

theorem charge_nonneg (width value : ℕ) : 0 ≤ charge width value := by
  unfold charge flatError tailError
  positivity

theorem charge_bound (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (value : ℕ)
    {scale : ℝ} (positive : 0 < scale) (large : 1 ≤ buffer width * scale) :
    charge width value / scale ≤
      fee width * (law data width residue).allowance (log width ^ (0.2 : ℝ)) value := by
  refine le_trans ?_ (fee_bound data width residue value)
  rw [div_le_iff₀ positive]
  exact (le_mul_of_one_le_left (charge_nonneg width value) large).trans_eq
    (by unfold charge; ring)

theorem mass_allowance (source : Character.Law) (width value : ℕ) :
    source.mass value ≤ source.allowance (log width ^ (0.2 : ℝ)) value := by
  have nonnegative := rpow_nonneg (log_natCast_nonneg width) (0.2 : ℝ)
  exact le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))

theorem fraction_le (profile : Character.Profile) (side : Bool) :
    profile.proportion side ≤ 1 := by
  rw [← profile.proportion_sum]
  exact single_le_sum (fun entry _ => profile.proportion_nonneg entry) (mem_univ side)

def Typical (profile : Character.Profile) (data : EndData) (width : ℕ) (residue : ℕ → ℕ)
    (side : Bool) (value : ℕ) : Prop :=
  ∃ tick : ℝ, log width / 2 ≤ tick ∧ tick ≤ 2 * log width ∧
    |tick - log width| ≤ drift width * log width ∧
    |data.blockRate width residue side value - predictionAt profile side value tick| ≤
      drift width * data.blockRate width residue side value + charge width value

theorem Family.typical (family : Family) : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ),
    data.Parameters width → value ∈ (law data width residue).samples →
    Typical (family.profile data width residue) data width residue side value := by
  filter_upwards [windows, family.weighted_error, floor_decay,
    drift_limit.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop 0]
    with width window error floor small pos
  intro data residue side value shape member
  have params : data.LayerParams width residue (law data width residue) :=
    family.params residue shape (by linarith only [window.large])
  have positive : 0 < log width := by linarith only [window.large]
  have valPos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  obtain ⟨tick, first, last, close, slope⟩ :=
    family.middle window shape small residue side valPos
  refine ⟨tick, first, last, close, ?_⟩
  have compare := unweight params (window.low_le shape) member (window.right data shape side value valPos)
  rw [abs_sub_comm] at compare
  have extra := family.span_cost side shape.denominator_pos pos member
    ((half_pos positive).le.trans first) slope
  have cost := error data residue side value shape member
  have total := (abs_sub_le _ (blockWeight data width residue side value) _).trans
    (add_le_add compare ((abs_sub_le _ (family.full data width residue side value) _).trans
      (add_le_add cost extra)))
  have realPos : 0 < (width : ℝ) := Nat.cast_pos.mpr pos
  have identity : (width : ℝ) * data.blockRate width residue side value =
      log width * (data.block width residue side value).card := by
    rw [EndData.blockRate, div_div_eq_mul_div]
    field_simp
  apply (mul_le_mul_iff_right₀ realPos).mp
  rw [← abs_of_pos realPos, ← abs_mul, abs_of_pos realPos, mul_sub, identity,
    mul_add (width : ℝ), mul_left_comm _ (drift width), identity]
  rw [drift, ← mul_assoc (_ / log width) (log width), div_mul_cancel₀ _ positive.ne', charge]
  rw [div_eq_mul_inv (width : ℝ) (value : ℝ)] at total
  unfold flatError at total ⊢
  linarith only [total, floor]

end Jacobsthal.Page
