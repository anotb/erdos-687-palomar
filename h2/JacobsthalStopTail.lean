-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalStopMean

@[expose] public section

open Real Filter Finset
open scoped Topology Classical

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

def calibrated (level : ℝ) (event pay : Payoff) (mean : Payoff → ℝ) :=
  mean (fun _ _ => 1) = 1 ∧ 0 ≤ mean event ∧ level * mean event ≤ mean pay

theorem mix_calibrated {Sample : Type} [Fintype Sample] (law : Paths.Law Sample)
    {level : ℝ} {event pay : Payoff} (means : Sample → Payoff → ℝ)
    (valid : ∀ sample, calibrated level event pay (means sample)) :
    calibrated level event pay (fun test => ∑ sample, law.weight sample * means sample test) := by
  refine ⟨?_, sum_nonneg fun sample _ => mul_nonneg (law.nonneg sample) (valid sample).2.1, ?_⟩
  · exact (sum_congr rfl fun sample _ => by rw [(valid sample).1, mul_one]).trans law.total
  · rw [mul_sum]
    apply sum_le_sum
    intro sample _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (valid sample).2.2 (law.nonneg sample)

theorem complete.calibrated_at {coeff base level : ℝ} {event pay : Payoff}
    {fuel width : ℕ} {residue : ℕ → ℕ} (done : complete coeff base fuel width residue)
    (localBound : ∀ child : ℕ, coeff * base / 2 ≤ log child → log child < base → ∀ table,
      0 ≤ event child table ∧ level * event child table ≤ pay child table) :
    calibrated level event pay (fun test => finish coeff base test fuel width residue) := by
  induction fuel generalizing width residue with
  | zero => exact ⟨rfl, localBound width done.1 done.2 residue⟩
  | succ fuel prior =>
    by_cases active : base ≤ log width
    · simp only [complete, active, ite_true] at done
      simp only [finish, active, ite_true, advance_eq done.1]
      exact mix_calibrated (returnLaw done.1) (fun index test => finish coeff base test fuel
        (cutWidth width (endpoint index)) (endpoint index).frame.residue) (fun index => prior (done.2 index))
    · simp only [complete, active, ite_false] at done
      simp only [finish, active, ite_false]
      exact ⟨rfl, localBound width done.1 done.2 residue⟩

def exceeds (pay : Payoff) (level : ℝ) : Payoff := fun child table =>
  if level ≤ pay child table then 1 else 0

theorem terminates.markov {coeff : ℝ} {width : ℕ} {residue : ℕ → ℕ}
    (done : terminates coeff width residue) {pay : Payoff}
    (nonnegative : ∀ child : ℕ, coeff * targetHeight width / 2 ≤ log child → ∀ table, 0 ≤ pay child table)
    (level : ℝ) : calibrated level (exceeds pay level) pay (fun test => terminalMean coeff test width residue) := by
  simp only [terminalMean, firstAfter, rounds, stoppedPay]
  refine mix_calibrated (firstLaw done.1) (fun prime test => finish coeff (targetHeight width) test
    (Return.Schedule.rank (log ((width - 1) / prime.val : ℕ) / targetHeight width))
    ((width - 1) / prime.val) ((Buchstab.Frame.root width residue).step prime.val).residue) ?_
  intro prime
  apply (done.2 prime).calibrated_at
  intro child high _ table
  unfold exceeds
  split_ifs with hit
  · exact ⟨zero_le_one, by simpa using hit⟩
  · exact ⟨le_rfl, by simpa using nonnegative child high table⟩

theorem Data.terminal_tail {profile balance : Profile} {size : ℝ} (data : Data profile balance size) :
    ∃ coeff offset : ℝ, 0 < coeff ∧ coeff ≤ 1 / 3 ∧ 1 ≤ offset ∧
      (∀ᶠ width : ℕ in atTop, ∀ residue, terminates coeff width residue ∧
        terminalMean coeff (fun _ _ => 1) width residue = 1) ∧
      ∀ seq : Obstruction, ∀ delta : ℝ, 0 < delta → Tendsto (fun index =>
        terminalMean coeff (exceeds (energy profile offset) (delta * log (log (seq.width index)) ^ 2))
          (seq.width index) (seq.residue index)) atTop (𝓝 0) := by
  obtain ⟨threshold, constant, facts, smooth⟩ := data.inputs
  obtain ⟨coeff, pos, third, _, stops, means⟩ := facts.terminal_mean smooth
  let pay := energy profile (constant + 1)
  have valid : ∀ᶠ width : ℕ in atTop, ∀ residue, terminates coeff width residue ∧
      ∀ level, calibrated level (exceeds pay level) pay (fun test => terminalMean coeff test width residue) := by
    filter_upwards [stops, targetHeight_grows.eventually_ge_atTop (4 * threshold / coeff)]
      with width done large residue
    refine ⟨done residue, (done residue).markov ?_⟩
    intro child high table
    exact zero_le_one.trans (facts.energy_one (by linarith [(div_le_iff₀ pos).mp large] :
      2 * threshold ≤ log child) table)
  refine ⟨coeff, constant + 1, pos, third, le_add_of_nonneg_left facts.nonneg,
    valid.mono (fun _ bound residue => ⟨(bound residue).1, ((bound residue).2 0).1⟩),
    fun seq delta positive => ?_⟩
  have upper := (means seq).div_const delta
  rw [zero_div] at upper
  have bounds := seq.width_limit.eventually valid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [bounds] with index bound
    exact ((bound (seq.residue index)).2 _).2.1
  · filter_upwards [bounds, (loglog_budget_limit.comp seq.width_limit).eventually_gt_atTop 0]
      with index bound high
    have scale : 0 < log (log (seq.width index)) ^ 2 := pow_pos high 2
    rw [le_div_iff₀ positive, le_div_iff₀ scale, mul_assoc, mul_comm]
    exact ((bound (seq.residue index)).2 _).2.2

end Jacobsthal.Signed.Boundary
