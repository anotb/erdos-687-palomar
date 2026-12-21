-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalMertens
public import JacobsthalSigned

@[expose] public section

open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Jacobsthal.Signed

open Mertens

def openBand (height : ℝ) : Finset ℕ :=
  (band (height / 4) (height / 2)).filter fun prime : ℕ ↦ height / 4 < log prime

def bandMass (height : ℝ) : ℝ := ∑ prime ∈ openBand height, 1 / (prime : ℝ)

theorem bandMass_error {height : ℝ} (large : 4 ≤ height) :
    |bandMass height - log 2| ≤ (2 * Mertens.constant + 1) / (height / 4) := by
  have separate : Disjoint (through (height / 4)) (openBand height) := by
    exact disjoint_left.mpr fun _ low inside ↦
      (mem_filter.mp inside).2.not_ge (through_mem.mp low).2
  have lower : through (height / 2 - 1) ⊆ through (height / 4) ∪ openBand height := by
    intro prime member
    obtain ⟨isPrime, below⟩ := through_mem.mp member
    rcases le_or_gt (log prime) (height / 4) with early | late
    · exact mem_union.mpr (Or.inl (through_mem.mpr ⟨isPrime, early⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr
      ⟨mem_band.mpr ⟨isPrime, late.le, by linarith⟩, late⟩))
  have upper : through (height / 4) ∪ openBand height ⊆ through (height / 2) := by
    intro prime member
    apply through_mem.mpr
    rcases mem_union.mp member with early | late
    · obtain ⟨isPrime, below⟩ := through_mem.mp early
      exact ⟨isPrime, by linarith⟩
    obtain ⟨isPrime, _, below⟩ := mem_band.mp (mem_filter.mp late).1
    exact ⟨isPrime, below.le⟩
  have low := sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ ↦ 1 / (prime : ℝ))
    lower (fun _ _ _ ↦ by positivity)
  have high := sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ ↦ 1 / (prime : ℝ))
    upper (fun _ _ _ ↦ by positivity)
  rw [sum_union separate] at low high
  have positive : 0 < height := by linarith
  have short : 0 < height / 2 - 1 := by linarith
  have scale : log (height / 2) - log (height / 4) = log 2 := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  have step := log_le_sub_one_of_pos (div_pos (show 0 < height / 2 by positivity) short)
  rw [log_div (by positivity) short.ne', div_sub_one short.ne', sub_sub_cancel] at step
  have base := abs_le.mp (cumulative (bound := height / 4) (by linarith))
  have left := (abs_le.mp (cumulative (bound := height / 2 - 1) (by linarith))).1
  have right := (abs_le.mp (cumulative (bound := height / 2) (by linarith))).2
  have relax {amount point : ℝ} (nonnegative : 0 ≤ amount) (fits : height / 4 ≤ point) :
      amount / point ≤ amount / (height / 4) :=
    div_le_div_of_nonneg_left nonnegative (by positivity) fits
  rw [bandMass, add_div, mul_div_assoc, abs_le]
  constructor
  · linarith only [base.2, left, step, low, scale,
      relax constant_nonneg (show height / 4 ≤ height / 2 - 1 by linarith),
      relax zero_le_one (show height / 4 ≤ height / 2 - 1 by linarith)]
  · linarith only [base.1, right, high, scale,
      relax constant_nonneg (show height / 4 ≤ height / 2 by linarith),
      show 0 ≤ 1 / (height / 4) by positivity]

theorem bandMass_limit : Tendsto bandMass atTop (𝓝 (log 2)) := by
  have vanish : Tendsto (fun height : ℝ ↦ (2 * Mertens.constant + 1) / (height / 4))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_id.atTop_div_const (by norm_num))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ vanish
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with height large
  rw [Real.dist_eq]
  exact bandMass_error large

end Jacobsthal.Signed
