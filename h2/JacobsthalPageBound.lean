-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBlockModel
public import JacobsthalIntersectionSize
public import JacobsthalAdaptiveFibers

@[expose] public section

open Real Finset Filter H2ANT.PrimeDistribution
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

structure Window (width : ℕ) : Prop where
  large : 400 ≤ log width
  size : exp 1 ≤ cap width
  low : exp (90 / 100 * log width) ≤ floorPoint width
  high : floorPoint width ≤ cap width
  right : ∀ data : EndData, data.Parameters width → ∀ (side : Bool) (value : ℕ),
    0 < value → data.plateRight width side value ≤ cap width
  order : 1 ≤ cutOrder width
  count : ∀ (data : EndData) (residue : ℕ → ℕ) (value : ℕ), data.Parameters width →
    ((smallParts (active data width residue value) width).card : ℝ) ≤
      exp (log width ^ (0.16 : ℝ)) ∧
      ∀ part ∈ smallParts (active data width residue value) width,
        (intersectionMod data part : ℝ) ≤ limitAt width

theorem windows : ∀ᶠ width : ℕ in atTop, Window width := by
  filter_upwards [window_bounds, size_bounds, log_budget_limit.eventually_ge_atTop 400]
    with width bounds sizes high
  obtain ⟨large, left, floor, right, upper⟩ := bounds
  exact ⟨high, large.trans right, left, floor.trans right, upper, sizes.1, sizes.2⟩

variable {data : EndData} {width value : ℕ} {residue : ℕ → ℕ} {side : Bool}

theorem Window.low_le (window : Window width) (shape : data.Parameters width) :
    data.low ≤ data.large := by
  obtain ⟨first, second⟩ := shape.switch_bounds window.large
  refine le_trans ?_ (first.trans second)
  rw [shape.low_eq, EndData.switchPoint]
  exact Nat.floor_mono (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le
    (by linarith only [window.large]) (by norm_num)))

theorem Window.edges (window : Window width) (shape : data.Parameters width) (side : Bool)
    (positive : 0 < value) :
    1 ≤ lowerEdge data width side value ∧ upperEdge data width side value ≤ cap width := by
  have floor := (one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 90 / 100)
    (log_natCast_nonneg width))).trans window.low
  exact ⟨floor.trans (le_max_left _ _), max_le window.high
    ((sub_le_self _ (shift_bounds side positive).1).trans (window.right data shape side value positive))⟩

def actual (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ)
    (part : Finset ℕ) :=
  ∑ tail ∈ primeSet data width residue side value part, logWeight width tail

theorem Family.local_estimate (family : Family) :
    ∃ speed constant : ℝ, 0 < speed ∧ 0 < constant ∧ ∀ᶠ width : ℕ in atTop,
      ∀ (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ),
      data.Parameters width → value ∈ (law data width residue).samples →
      ∀ part ∈ smallParts (active data width residue value) width,
        |actual data width residue side value part - family.piece data width residue side value part| ≤
          2 * (constant * remainder speed (cap width)) := by
  obtain ⟨speed, constant, positive, pos, bound⟩ := family.theta_estimate
  refine ⟨speed, constant, positive, pos, ?_⟩
  filter_upwards [windows, window_region family.speed_pos] with width window region
  intro data residue side value shape member part listed
  have inside := (mem_smallParts.mp listed).1
  have size := (window.count data residue value shape).2 _ listed
  have key := shape.denominator_pos
  let valid : NeZero (intersectionMod data part) := ⟨(intersectionMod_pos key inside).ne'⟩
  have unit := intersection_unit side key shape.reduced member inside
  have coprime : Nat.Coprime (representative data residue side value part)
      (intersectionMod data part) := by
    rw [← ZMod.isUnit_iff_coprime, representative_hit side key inside]
    exact unit
  obtain ⟨left, right⟩ := window.edges shape side (Nat.pos_of_ne_zero (mem_filter.mp member).2.1)
  have order := edge_order data width side value
  have lower := bound window.size region size coprime left (order.trans right)
  have upper := bound window.size region size coprime (left.trans order) right
  rw [actual, prime_weight side key window.low member inside, family.piece_eq key,
    sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add upper lower)

end Jacobsthal.Page
