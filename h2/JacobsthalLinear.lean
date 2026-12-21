-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFactorialDecay
public import AnalyticNumberTheory.SieveMethods.LinearSieveTransition

@[expose] public section

open Real AnalyticNumberTheory.SieveMethods

noncomputable section

namespace Jacobsthal.Signed.Boundary.Linear

def scaled (upper : Bool) (state : ℝ) :=
  exp (-eulerMascheroniConstant) * linearSieveProfile upper state

def profile : Profile := fun upper state => max 1 state * scaled upper state

def balance : Profile := fun upper state =>
  polarity upper * (profile upper state - state * scaled (!upper) (state - 1)) / 2

theorem continuous_scaled (upper : Bool) : Continuous (scaled upper) :=
  continuous_const.mul (continuous_linearSieveProfile upper)

theorem normalize : exp (-eulerMascheroniConstant) * (2 * exp eulerMascheroniConstant) = 2 := by
  rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem scaled_bounds (upper : Bool) (state : ℝ) : scaled upper state ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨low, high⟩ := linearSieveProfile_bounds upper state
  exact ⟨mul_nonneg (exp_pos _).le low,
    (mul_le_mul_of_nonneg_left high (exp_pos _).le).trans_eq normalize⟩

theorem flat (state : ℝ) (low : state ≤ 3) : profile true state = 2 := by
  have pos : 0 < max 1 state := zero_lt_one.trans_le (le_max_left _ _)
  have value := linearSieveUpper_eq_of_le_three
    (show max 1 state ∈ Set.Icc 1 3 from ⟨le_max_left .., max_le (by norm_num) low⟩)
  change max 1 state * (exp (-eulerMascheroniConstant) * linearSieveUpper (max 1 state)) = 2
  rw [value, ← mul_div_assoc, normalize]
  field_simp

theorem scaled_zero (state : ℝ) (low : state ≤ 2) : scaled false state = 0 := by
  have value := (linearSieve_initial
    (show max 1 state ∈ Set.Icc 1 2 from ⟨le_max_left .., max_le (by norm_num) low⟩)).2
  change exp (-eulerMascheroniConstant) * linearSieveLower (max 1 state) = 0
  rw [value, mul_zero]

theorem flatNeg (state : ℝ) (low : state ≤ 2) : profile false state = 0 := by
  rw [profile, scaled_zero state low, mul_zero]

theorem unit (state : ℝ) (low : state ≤ 3) : balance true state = 1 := by
  norm_num [balance, polarity, flat state low, scaled_zero (state - 1) (by linarith)]

theorem polarity_abs (upper : Bool) : |polarity upper| = 1 := by
  cases upper <;> norm_num [polarity]

theorem growth (upper : Bool) (state : ℝ) (low : 1 ≤ state) :
    |profile upper state| ≤ 2 * state := by
  have pos : 0 ≤ state := by linarith
  obtain ⟨small, large⟩ := scaled_bounds upper state
  rw [profile, max_eq_right low, abs_of_nonneg (mul_nonneg pos small), mul_comm]
  exact mul_le_mul_of_nonneg_right large pos

theorem profile_error (upper : Bool) {state : ℝ} (count : ℕ)
    (high : (count : ℝ) + 1 ≤ state) :
    |profile upper state - state * exp (-eulerMascheroniConstant)| ≤
      2 * (1 / (count.factorial : ℝ)) := by
  have low : 1 ≤ state := by linarith [Nat.cast_nonneg (α := ℝ) count]
  have pos : 0 < state := by linarith
  have bound := linearSieve_factorial_error upper count high
  rw [profile, max_eq_right low, scaled, linearSieveProfile, max_eq_right low,
    ← mul_sub, ← mul_sub_one, abs_mul, abs_mul, abs_of_pos pos, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left bound (exp_pos _).le) pos.le).trans_eq ?_
  rw [← mul_div_assoc, normalize]
  field_simp

theorem balance_error (upper : Bool) {state : ℝ} (count : ℕ)
    (high : (count : ℝ) + 2 ≤ state) :
    |balance upper state| ≤ 3 * (1 / (count.factorial : ℝ)) := by
  have low : 2 ≤ state := by linarith [Nat.cast_nonneg (α := ℝ) count]
  have first := profile_error upper (state := state) count (by linarith)
  have second := profile_error (!upper) (state := state - 1) count (by linarith)
  rw [profile, max_eq_right (show 1 ≤ state - 1 by linarith), ← mul_sub, abs_mul,
    abs_of_pos (show 0 < state - 1 by linarith)] at second
  have third := mul_le_mul_of_nonneg_right (show state ≤ 2 * (state - 1) by linarith)
    (abs_nonneg (scaled (!upper) (state - 1) - exp (-eulerMascheroniConstant)))
  have shift : |state * scaled (!upper) (state - 1) - state * exp (-eulerMascheroniConstant)| ≤
      4 * (1 / (count.factorial : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (show 0 < state by linarith)]
    linarith only [third, second]
  rw [balance, abs_div, abs_mul, polarity_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have triangle := abs_sub_le (profile upper state) (state * exp (-eulerMascheroniConstant))
    (state * scaled (!upper) (state - 1))
  rw [abs_sub_comm (state * exp (-eulerMascheroniConstant))] at triangle
  linarith only [triangle, first, shift]

end Jacobsthal.Signed.Boundary.Linear
