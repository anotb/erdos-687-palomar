-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalStopPath

@[expose] public section

open Real Filter Finset Jacobsthal.Return
open scoped Topology

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node

def targetHeight (width : ℕ) := log width ^ (0.01 : ℝ)

theorem targetHeight_grows : Tendsto targetHeight atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).comp log_budget_limit

theorem first_high : ∀ᶠ width : ℕ in atTop, ∀ prime : Choices width,
    targetHeight width ≤ log ((width - 1) / prime.val : ℕ) := by
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.99)).comp log_budget_limit
  filter_upwards [log_budget_limit.eventually_gt_atTop 0,
    tiny.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with width high small prime
  change log width ^ (-(0.99 : ℝ)) ≤ 1 / 4 at small
  rw [show -(0.99 : ℝ) = 0.01 - 1 by norm_num, rpow_sub_one high.ne', div_le_iff₀ high] at small
  obtain ⟨isPrime, above, below⟩ := mem_band.mp (mem_filter.mp prime.property).1
  have primePos : 0 < (prime.val : ℝ) := Nat.cast_pos.mpr isPrime.pos
  have widthPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg width)).mp high)
  have square : prime.val * prime.val < width := by
    have bound : log ((prime.val : ℝ) * prime.val) < log width := by
      rw [log_mul primePos.ne' primePos.ne']
      linarith
    exact_mod_cast (log_lt_log_iff (mul_pos primePos primePos) widthPos).mp bound
  have fits : prime.val ≤ (width - 1) / prime.val :=
    (Nat.le_div_iff_mul_le isPrime.pos).mpr (by omega)
  exact (show targetHeight width ≤ log prime.val by unfold targetHeight; linarith).trans
    (log_le_log primePos (Nat.cast_le.mpr fits))

def terminalMean (coeff : ℝ) (pay : Payoff) (width : ℕ) (residue : ℕ → ℕ) :=
  firstAfter 0 (stoppedPay coeff (targetHeight width) pay) width residue

def terminates (coeff : ℝ) (width : ℕ) (residue : ℕ → ℕ) :=
  0 < bandMass (log width) ∧ ∀ prime : Choices width,
    let child := (width - 1) / prime.val
    complete coeff (targetHeight width) (Schedule.rank (log child / targetHeight width)) child
      ((Buchstab.Frame.root width residue).step prime.val).residue

theorem Inputs.terminal_mean {profile balance : Profile} {threshold constant : ℝ}
    (facts : Inputs profile threshold constant) (smooth : Smooth profile balance constant) :
    ∃ coeff : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧
      (∃ cost : ℝ, 0 ≤ cost ∧ ∀ᶠ base : ℝ in atTop, ∀ width : ℕ, base ≤ log width → ∀ residue,
        StopRow (energy profile (constant + 1)) cost coeff base width residue) ∧
      (∀ᶠ width : ℕ in atTop, ∀ residue, terminates coeff width residue) ∧
      ∀ seq : Obstruction, Tendsto (fun index => terminalMean coeff (energy profile (constant + 1))
        (seq.width index) (seq.residue index) / log (log (seq.width index)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨coeff, factor, pos, third, _, rows, stops⟩ := facts.stopped smooth
  have bounds : ∀ᶠ width : ℕ in atTop, ∀ residue, terminates coeff width residue ∧
      0 ≤ terminalMean coeff (energy profile (constant + 1)) width residue ∧
      terminalMean coeff (energy profile (constant + 1)) width residue ≤
        factor * firstMean profile constant width residue := by
    filter_upwards [first_atoms, first_high, targetHeight_grows.eventually stops]
      with width atoms high stop residue
    obtain ⟨positive, _⟩ := atoms
    have valid (prime : Choices width) := stop _ (high prime)
      ((Buchstab.Frame.root width residue).step prime.val).residue
    simp only [terminalMean, firstAfter, rounds]
    refine ⟨⟨positive, fun prime => (valid prime).1⟩, ?_, ?_⟩
    · exact sum_nonneg fun prime _ => mul_nonneg ((firstLaw positive).nonneg prime) (valid prime).2.1
    · rw [← first_expectation positive, mul_sum]
      apply sum_le_sum
      intro prime _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (valid prime).2.2 ((firstLaw positive).nonneg prime)
  refine ⟨coeff, pos, third, rows,
    bounds.mono (fun _ bound residue => (bound residue).1), fun seq => ?_⟩
  have upper := (facts.obstruction_mean seq).const_mul factor
  rw [mul_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [seq.width_limit.eventually bounds] with index bound
    exact div_nonneg (bound (seq.residue index)).2.1 (sq_nonneg _)
  · filter_upwards [seq.width_limit.eventually bounds] with index bound
    exact (div_le_div_of_nonneg_right (bound (seq.residue index)).2.2
      (sq_nonneg (log (log (seq.width index))))).trans_eq (mul_div_assoc _ _ _)

theorem Data.terminal_mean {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff offset : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 1 ≤ offset ∧
      (∀ᶠ width : ℕ in atTop, ∀ residue, terminates coeff width residue) ∧
      ∀ seq : Obstruction, Tendsto (fun index => terminalMean coeff (energy profile offset)
        (seq.width index) (seq.residue index) / log (log (seq.width index)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨threshold, constant, facts, smooth⟩ := data.inputs
  obtain ⟨coeff, pos, third, _, done, bound⟩ := facts.terminal_mean smooth
  exact ⟨coeff, constant + 1, pos, third, le_add_of_nonneg_left facts.nonneg, done, bound⟩

end Jacobsthal.Signed.Boundary
