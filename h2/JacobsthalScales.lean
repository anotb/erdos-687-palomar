-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter Real
open scoped Topology

namespace Jacobsthal

noncomputable def lengthScale (rate : ℝ) (budget : ℕ) : ℝ :=
  (budget : ℝ) ^ 2 * exp (-rate * log (log budget) ^ 2)

def Target : Prop := ∃ rate constant : ℝ, 0 < rate ∧ 0 < constant ∧
  ∀ᶠ budget : ℕ in atTop, (jacobsthal budget : ℝ) ≤ constant * lengthScale rate budget

noncomputable def speed (index : ℕ) : ℝ := 1 / ((index : ℝ) + 1)

noncomputable def trialWidth (index budget : ℕ) := ⌈lengthScale (speed index) budget⌉₊

structure Obstruction where
  budget : ℕ → ℕ
  primes : ℕ → Finset ℕ
  residue : ℕ → ℕ → ℕ
  growing : ∀ index, index + 1 ≤ budget index
  logarithms : ∀ index : ℕ, (index : ℝ) ≤ speed index * log (log (budget index))
  primality : ∀ index, ∀ prime ∈ primes index, Nat.Prime prime
  size : ∀ index, (primes index).card ≤ budget index
  cover : ∀ index, Covers (primes index) (residue index) (trialWidth index (budget index))

theorem speed_pos (index : ℕ) : 0 < speed index := by unfold speed; positivity

theorem speed_limit : Tendsto speed atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem log_budget_limit : Tendsto (fun budget : ℕ ↦ log budget) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglog_budget_limit : Tendsto (fun budget : ℕ ↦ log (log budget)) atTop atTop :=
  tendsto_log_atTop.comp log_budget_limit

theorem loglog_square_small : Tendsto (fun budget : ℕ ↦ log (log budget) ^ 2 / log budget)
    atTop (𝓝 0) :=
  (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp log_budget_limit

theorem scale_exponential {budget : ℕ} (positive : 0 < budget) (rate : ℝ) :
    lengthScale rate budget = exp (2 * log budget - rate * log (log budget) ^ 2) := by
  rw [lengthScale, sub_eq_add_neg, exp_add, two_mul, exp_add, exp_log (by positivity),
    neg_mul, sq]

theorem scale_lower : ∀ᶠ budget : ℕ in atTop, ∀ index,
    (budget : ℝ) ≤ lengthScale (speed index) budget := by
  filter_upwards [eventually_ge_atTop 1, log_budget_limit.eventually_gt_atTop 0,
    loglog_square_small.eventually_lt_const zero_lt_one] with budget positive logPos small index
  have square := (div_lt_one logPos).mp small
  have unit : speed index ≤ 1 := by
    unfold speed
    exact (div_le_one (by positivity)).mpr (by simp)
  have cost := mul_le_mul_of_nonneg_right unit (sq_nonneg (log (log budget)))
  rw [scale_exponential positive]
  exact (exp_log (show (0 : ℝ) < budget by positivity)).symm.le.trans
    (exp_le_exp.mpr (by linarith))

theorem obstruction_of_not_target (failure : ¬ Target) : Nonempty Obstruction := by
  have choose_budget (index : ℕ) : ∃ budget : ℕ, index + 1 ≤ budget ∧
      (index : ℝ) ≤ speed index * log (log budget) ∧
      trialWidth index budget < jacobsthal budget := by
    have frequent : ∃ᶠ budget : ℕ in atTop,
        ¬ (jacobsthal budget : ℝ) ≤ 2 * lengthScale (speed index) budget := by
      simp only [Filter.Frequently, not_not]
      exact fun bound ↦ failure ⟨speed index, 2, speed_pos index, by norm_num, bound⟩
    have large := (loglog_budget_limit.const_mul_atTop (speed_pos index)).eventually_ge_atTop
      (index : ℝ)
    obtain ⟨budget, overshoot, high, logs, scales⟩ :=
      (frequent.and_eventually ((eventually_ge_atTop (index + 1)).and
        (large.and scale_lower))).exists
    refine ⟨budget, high, logs, ?_⟩
    have bound : (1 : ℝ) ≤ lengthScale (speed index) budget :=
      le_trans (by exact_mod_cast (show 1 ≤ budget by omega)) (scales index)
    have rounded := Nat.ceil_lt_add_one (zero_le_one.trans bound)
    apply Nat.cast_lt (α := ℝ) |>.mp
    unfold trialWidth
    linarith
  choose budget high logs tooShort using choose_budget
  choose primes residue primality size cover using fun index ↦ lt_jacobsthal_iff.mp (tooShort index)
  exact ⟨⟨budget, primes, residue, high, logs, primality, size, cover⟩⟩

namespace Obstruction

variable (seq : Obstruction)

noncomputable def width (index : ℕ) : ℕ := trialWidth index (seq.budget index)

theorem budget_pos (index : ℕ) : 0 < seq.budget index :=
  lt_of_lt_of_le (Nat.succ_pos _) (seq.growing index)

theorem budget_limit : Tendsto seq.budget atTop atTop :=
  tendsto_atTop_mono (fun index ↦ (Nat.le_succ index).trans (seq.growing index)) tendsto_id

theorem width_ge : ∀ᶠ index in atTop, seq.budget index ≤ seq.width index := by
  filter_upwards [seq.budget_limit.eventually scale_lower] with index lower
  exact Nat.cast_le (α := ℝ) |>.mp ((lower index).trans (Nat.le_ceil _))

theorem width_limit : Tendsto seq.width atTop atTop :=
  tendsto_atTop_mono' _ seq.width_ge seq.budget_limit

theorem savings_limit : Tendsto (fun index ↦ speed index * log (log (seq.budget index)))
    atTop atTop := tendsto_atTop_mono seq.logarithms tendsto_natCast_atTop_atTop

theorem not_target (seq : Obstruction) : ¬Target := by
  rintro ⟨rate, constant, positive, factor, uniform⟩
  have grows := (loglog_budget_limit.comp seq.budget_limit).atTop_mul_atTop₀
    (loglog_budget_limit.comp seq.budget_limit)
  have enough := (grows.const_mul_atTop (half_pos positive)).eventually_ge_atTop (log constant)
  obtain ⟨index, upper, small, high⟩ := ((seq.budget_limit.eventually uniform).and
    ((speed_limit.eventually_lt_const (half_pos positive)).and enough)).exists
  have compare : constant * lengthScale rate (seq.budget index) ≤
      lengthScale (speed index) (seq.budget index) := by
    have penalty := mul_le_mul_of_nonneg_right small.le
      (sq_nonneg (log (log (seq.budget index))))
    change log constant ≤ rate / 2 * (log (log (seq.budget index)) * log (log (seq.budget index))) at high
    rw [scale_exponential (seq.budget_pos index), scale_exponential (seq.budget_pos index),
      ← exp_log factor, ← exp_add, exp_le_exp]
    nlinarith
  have large := lt_jacobsthal_iff.mpr
    ⟨seq.primes index, seq.residue index, seq.primality index, seq.size index, seq.cover index⟩
  exact (not_lt_of_ge (Nat.cast_le (α := ℝ) |>.mp ((upper.trans compare).trans (Nat.le_ceil _)))) large

end Obstruction

theorem target_iff : Target ↔ IsEmpty Obstruction := by
  constructor
  · exact fun target ↦ ⟨fun seq ↦ seq.not_target target⟩
  · intro empty
    by_contra failure
    exact empty.false (obstruction_of_not_target failure).some

end Jacobsthal
