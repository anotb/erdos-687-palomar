-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalReturnLaw
public import JacobsthalChildScale
public import JacobsthalLeafFloor
public import JacobsthalSchedule

@[expose] public section

open Finset Real Filter
open scoped Topology

noncomputable section

namespace Jacobsthal.Signed.Boundary

open Node Node.Envelope

def rounds : ℕ → Payoff → Payoff
  | 0, pay => pay
  | depth + 1, pay => fun width => advance (baseCut width) (rounds depth pay) width

def ready : ℕ → ℕ → (ℕ → ℕ) → Prop
  | 0, _, _ => True
  | depth + 1, width, residue => 0 < returnMass (baseCut width) width residue ∧
      ∀ index : Slots width (baseCut width) residue,
        ready depth (cutWidth width (endpoint index)) (endpoint index).frame.residue

variable {profile balance : Profile} {threshold constant : ℝ}

theorem Inputs.round_bounds (facts : Inputs profile threshold constant)
    (smooth : Smooth profile balance constant) (depth : ℕ) :
    ∀ᶠ width : ℕ in atTop, ∀ residue : ℕ → ℕ, ready depth width residue ∧
      0 ≤ rounds depth (energy profile (constant + 1)) width residue ∧
      rounds depth (energy profile (constant + 1)) width residue ≤
        (3 + (constant + 1)) ^ depth * energy profile (constant + 1) width residue := by
  have offset : 0 ≤ constant + 1 := add_nonneg facts.nonneg zero_le_one
  have high := log_budget_limit.eventually_ge_atTop (2 * threshold)
  induction depth with
  | zero =>
    filter_upwards [high] with width long residue
    exact ⟨trivial, zero_le_one.trans (facts.energy_one long residue), by simp [rounds]⟩
  | succ depth prior =>
    obtain ⟨bound, valid⟩ := eventually_atTop.mp prior
    have rows := facts.uniform_first_return smooth (factor := 1) zero_lt_one offset
    filter_upwards [rows, high, baseCut_small (multiplier (reserve constant)),
      baseCut_grows.eventually_gt_atTop (log ((bound : ℝ) + 1))] with width row long limits big residue
    have estimates := row (baseCut width) (by simp [baseCut]) limits.1 residue
    obtain ⟨positive, step⟩ := normalize_energy offset limits.2 (facts.energy_one long residue)
      estimates.1 estimates.2.1
    have children (index : Slots width (baseCut width) residue) :=
      valid _ (leaf_large big limits.1 residue index) (endpoint index).frame.residue
    have factor : 0 ≤ (3 + (constant + 1)) ^ depth := by positivity
    have bounds := advance_bounds positive (rounds depth (energy profile (constant + 1)))
      (energy profile (constant + 1)) (factor := (3 + (constant + 1)) ^ depth)
      (fun index => (children index).2)
    refine ⟨⟨positive, fun index => (children index).1⟩, bounds.1, bounds.2.trans ?_⟩
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left step factor

def firstAfter (depth : ℕ) (pay : Payoff) (width : ℕ) (residue : ℕ → ℕ) :=
  (∑ prime : Choices width, ((1 / (prime.val : ℝ)) / bandMass (log width)) *
    rounds depth pay ((width - 1) / prime.val)
      ((Buchstab.Frame.root width residue).step prime.val).residue)

theorem Inputs.after_bounds (facts : Inputs profile threshold constant)
    (smooth : Smooth profile balance constant) (depth : ℕ) :
    ∀ᶠ width : ℕ in atTop, ∀ residue : ℕ → ℕ,
      (0 < bandMass (log width) ∧ ∀ prime : Choices width, ready depth ((width - 1) / prime.val)
        ((Buchstab.Frame.root width residue).step prime.val).residue) ∧
      0 ≤ firstAfter depth (energy profile (constant + 1)) width residue ∧
      firstAfter depth (energy profile (constant + 1)) width residue ≤
        (3 + (constant + 1)) ^ depth * firstMean profile constant width residue := by
  filter_upwards [first_atoms, eventually_children (facts.round_bounds smooth depth)]
    with width atoms children residue
  obtain ⟨positive, _⟩ := atoms
  have valid (prime : Choices width) := children prime
    ((Buchstab.Frame.root width residue).step prime.val).residue
  refine ⟨⟨positive, fun prime => (valid prime).1⟩, ?_, ?_⟩
  · exact sum_nonneg fun prime _ => mul_nonneg ((firstLaw positive).nonneg prime) (valid prime).2.1
  · rw [← first_expectation positive, mul_sum]
    apply sum_le_sum
    intro prime _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (valid prime).2.2 ((firstLaw positive).nonneg prime)

theorem Data.fixed_rounds {size : ℝ} (data : Data profile balance size) :
    ∃ offset : ℝ, 1 ≤ offset ∧ ∀ seq : Obstruction, ∀ depth : ℕ,
      Tendsto (fun index => firstAfter depth (energy profile offset) (seq.width index)
        (seq.residue index) / log (log (seq.width index)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨threshold, constant, facts, smooth⟩ := data.inputs
  refine ⟨constant + 1, le_add_of_nonneg_left facts.nonneg, fun seq depth => ?_⟩
  have upper := (facts.obstruction_mean seq).const_mul ((3 + (constant + 1)) ^ depth)
  rw [mul_zero] at upper
  have bounds := seq.width_limit.eventually (facts.after_bounds smooth depth)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [bounds] with index bound
    exact div_nonneg (bound (seq.residue index)).2.1 (sq_nonneg _)
  · filter_upwards [bounds] with index bound
    exact (div_le_div_of_nonneg_right (bound (seq.residue index)).2.2
      (sq_nonneg (log (log (seq.width index))))).trans_eq (mul_div_assoc _ _ _)

theorem Data.growing_rounds {size : ℝ} (data : Data profile balance size) :
    ∃ offset : ℝ, 1 ≤ offset ∧ ∀ seq : Obstruction,
      ∃ depth : ℕ → ℕ, Tendsto depth atTop atTop ∧
        ∀ᶠ index in atTop, ∀ steps ≤ depth index,
          let width := seq.width index
          let residue := seq.residue index
          0 < bandMass (log width) ∧
          (∀ prime : Choices width, ready steps ((width - 1) / prime.val)
            ((Buchstab.Frame.root width residue).step prime.val).residue) ∧
          firstAfter steps (energy profile offset) width residue / log (log width) ^ 2 ≤
            1 / ((depth index : ℝ) + 1) := by
  classical
  obtain ⟨threshold, constant, facts, smooth⟩ := data.inputs
  refine ⟨constant + 1, le_add_of_nonneg_left facts.nonneg, fun seq => ?_⟩
  let good (index limit : ℕ) := ∀ steps ∈ Set.Iic limit,
    let width := seq.width index
    let residue := seq.residue index
    0 < bandMass (log width) ∧
    (∀ prime : Choices width, ready steps ((width - 1) / prime.val)
      ((Buchstab.Frame.root width residue).step prime.val).residue) ∧
    firstAfter steps (energy profile (constant + 1)) width residue / log (log width) ^ 2 ≤
      1 / ((limit : ℝ) + 1)
  have eventuallyGood (limit : ℕ) : ∀ᶠ index in atTop, good index limit := by
    unfold good
    apply (eventually_all_finite (Set.finite_Iic limit)).mpr
    intro steps _
    have upper := (facts.obstruction_mean seq).const_mul ((3 + (constant + 1)) ^ steps)
    rw [mul_zero] at upper
    filter_upwards [seq.width_limit.eventually (facts.after_bounds smooth steps),
      upper.eventually_le_const (by positivity : 0 < 1 / ((limit : ℝ) + 1))] with index bounds small
    obtain ⟨⟨positive, valid⟩, _, estimate⟩ := bounds (seq.residue index)
    refine ⟨positive, valid, (div_le_div_of_nonneg_right estimate (sq_nonneg _)).trans ?_⟩
    rw [mul_div_assoc]
    exact small
  let depth (index : ℕ) := Nat.findGreatest (good index) index
  have grows : Tendsto depth atTop atTop := by
    apply tendsto_atTop.2
    intro limit
    filter_upwards [eventually_ge_atTop limit, eventuallyGood limit] with index large valid
    exact le_of_not_gt fun short => Nat.findGreatest_is_greatest short large valid
  refine ⟨depth, grows, ?_⟩
  filter_upwards [grows.eventually_gt_atTop 0] with index positive
  exact Nat.findGreatest_of_ne_zero (P := good index) (n := index) rfl positive.ne'

end Jacobsthal.Signed.Boundary
