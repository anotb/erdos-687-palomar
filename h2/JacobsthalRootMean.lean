-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalEnergyFloor
public import JacobsthalBandMass

@[expose] public section

open Real Filter Finset
open scoped Topology

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Buchstab

def firstPay (profile : Profile) (constant : ℝ) (width : ℕ) (residue : ℕ → ℕ) (prime : ℕ) :=
  Node.energy profile (constant + 1) ((width - 1) / prime) ((Frame.root width residue).step prime).residue

def firstSum (profile : Profile) (constant : ℝ) (width : ℕ) (residue : ℕ → ℕ) :=
  ∑ prime ∈ openBand (log width), (1 / (prime : ℝ)) * firstPay profile constant width residue prime

def firstMean (profile : Profile) (constant : ℝ) (width : ℕ) (residue : ℕ → ℕ) :=
  firstSum profile constant width residue / bandMass (log width)

variable {profile : Profile} {constant threshold : ℝ} {width : ℕ}

theorem Inputs.root_identity (facts : Inputs profile threshold constant) (residue : ℕ → ℕ)
    (positive : 0 < log width) :
    defect profile false (Frame.root width residue) (log width) (log width / 2) =
      ((rootSet width residue).card : ℝ) * log width ^ 2 / width := by
  have widthPos : (0 : ℝ) < width := zero_lt_one.trans (Real.log_pos_iff (Nat.cast_nonneg width) |>.mp positive)
  have root : exp (log width / 2) = √(width : ℝ) := by
    rw [← Real.sqrt_sq (exp_pos _).le, sq, ← exp_add, add_halves, exp_log widthPos]
  have flat := facts.flatNeg (log width / (log width / 2))
    ((div_le_iff₀ (by positivity : 0 < log width / 2)).mpr (by linarith))
  rw [defect, model, flat, pointCost, exp_log widthPos, count, root, at_root]
  simp only [Frame.root, polarity, Bool.false_eq_true, ite_false]
  ring

theorem Inputs.first_sum_bounds (facts : Inputs profile threshold constant) (residue : ℕ → ℕ)
    (long : 8 * threshold ≤ log width) :
    0 ≤ firstSum profile constant width residue ∧
    firstSum profile constant width residue ≤
      ((rootSet width residue).card : ℝ) * log width ^ 2 / width + (10 * constant + 32) +
        bandMass (log width) := by
  have high := facts.high
  have bound := facts.first_band residue (by linarith : 2 * threshold ≤ log width)
  rw [facts.root_identity residue (by linarith)] at bound
  let pay := fun prime => Node.energy profile constant ((width - 1) / prime)
    ((Frame.root width residue).step prime).residue
  have changePay (prime : ℕ) : firstPay profile constant width residue prime = pay prime + 1 := by
    unfold firstPay pay Node.energy
    ring
  constructor
  · apply sum_nonneg
    intro prime member
    exact mul_nonneg (by positivity) (zero_le_one.trans
      (facts.first_energy_one long residue (mem_filter.mp member).1))
  · unfold firstSum
    simp only [changePay, mul_add, mul_one, sum_add_distrib]
    refine add_le_add (le_trans ?_ bound) le_rfl
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro prime member _
    have nonnegative : 1 ≤ firstPay profile constant width residue prime :=
      facts.first_energy_one long residue member
    rw [changePay] at nonnegative
    exact mul_nonneg (by positivity) (show 0 ≤ pay prime by linarith)

theorem Inputs.mean_limit (facts : Inputs profile threshold constant)
    (width : ℕ → ℕ) (residue : ℕ → ℕ → ℕ) (grows : Tendsto width atTop atTop)
    (tiny : Tendsto (fun index => ((rootSet (width index) (residue index)).card : ℝ) *
      log (width index) ^ 2 / (width index) / log (log (width index)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun index => firstMean profile constant (width index) (residue index) /
      log (log (width index)) ^ 2) atTop (𝓝 0) := by
  have logs := log_budget_limit.comp grows
  have masses : Tendsto (fun index => bandMass (log (width index))) atTop (𝓝 (log 2)) :=
    bandMass_limit.comp logs
  have high := loglog_budget_limit.comp grows
  have scale : Tendsto (fun index => log (log (width index)) ^ 2) atTop atTop := by
    simpa only [sq, Function.comp_def] using high.atTop_mul_atTop₀ high
  have overhead := ((tendsto_const_nhds (x := 10 * constant + 32)).add masses).div_atTop scale
  have upper := tiny.add overhead
  rw [add_zero] at upper
  have totals : Tendsto (fun index => firstSum profile constant (width index) (residue index) /
      log (log (width index)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
    · filter_upwards [logs.eventually_ge_atTop (8 * threshold)] with index long
      exact div_nonneg (facts.first_sum_bounds (residue index) long).1 (sq_nonneg _)
    · filter_upwards [logs.eventually_ge_atTop (8 * threshold)] with index long
      refine (div_le_div_of_nonneg_right (facts.first_sum_bounds (residue index) long).2
        (sq_nonneg (log (log (width index))))).trans_eq ?_
      rw [add_assoc, add_div]
  have normalized := totals.div masses (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [zero_div] at normalized
  exact normalized.congr (fun _ => div_right_comm _ _ _)

theorem Inputs.obstruction_mean (facts : Inputs profile threshold constant) (seq : Obstruction) :
    Tendsto (fun index => firstMean profile constant (seq.width index) (seq.residue index) /
      log (log (seq.width index)) ^ 2) atTop (𝓝 0) :=
  facts.mean_limit seq.width seq.residue seq.width_limit seq.root_limit

end Jacobsthal.Signed.Boundary
