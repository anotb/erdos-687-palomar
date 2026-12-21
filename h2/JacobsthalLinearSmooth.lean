-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLinearFTC
public import JacobsthalFar

@[expose] public section

open Real

noncomputable section

namespace Jacobsthal.Signed.Boundary.Linear

theorem scaled_lipschitz (upper : Bool) {first last : ℝ} (low : 1 ≤ first)
    (order : first ≤ last) :
    |scaled upper last - scaled upper first| ≤ 4 * (last - first) := by
  have bound := profile_lipschitz upper low order
  have high := low.trans order
  have factor := scaled_bounds upper first
  have shift : |(last - first) * scaled upper first| ≤ (last - first) * 2 := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr order) factor.1)]
    exact mul_le_mul_of_nonneg_left factor.2 (sub_nonneg.mpr order)
  calc
    _ ≤ |last * (scaled upper last - scaled upper first)| := by
      rw [abs_mul, abs_of_pos (zero_lt_one.trans_le high)]
      exact le_mul_of_one_le_left (abs_nonneg _) high
    _ = |(profile upper last - profile upper first) - (last - first) * scaled upper first| := by
      rw [profile, profile, max_eq_right high, max_eq_right low]
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith only [bound, shift])

theorem balance_lipschitz_above (upper : Bool) {first last : ℝ} (low : 2 ≤ first)
    (order : first ≤ last) :
    |balance upper last - balance upper first| ≤ 4 * (last - first) := by
  have start := profile_lipschitz upper (show 1 ≤ first by linarith) order
  have before : 1 ≤ first - 1 := by linarith
  have steps := sub_le_sub_right order 1
  have delayed := profile_lipschitz (!upper) before steps
  have extra := scaled_lipschitz (!upper) before steps
  have identity (state : ℝ) (high : 2 ≤ state) :
      state * scaled (!upper) (state - 1) =
        profile (!upper) (state - 1) + scaled (!upper) (state - 1) := by
    rw [profile, max_eq_right (show 1 ≤ state - 1 by linarith)]
    ring
  rw [balance, balance, identity last (low.trans order), identity first low, ← sub_div, ← mul_sub,
    abs_div, abs_mul, polarity_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  rw [abs_le] at start delayed extra ⊢
  constructor <;> linarith only [start, delayed, extra]

theorem balance_lipschitz (upper : Bool) {first last : ℝ}
    (odd : upper = false → 2 ≤ first) (order : first ≤ last) :
    |balance upper last - balance upper first| ≤ 4 * (last - first) := by
  by_cases low : 2 ≤ first
  · exact balance_lipschitz_above upper low order
  have isUpper : upper = true := by cases upper <;> simp_all
  subst upper
  rw [unit first (by linarith)]
  rcases le_total last 2 with small | high
  · rw [unit last (by linarith), sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr order)
  · have bound := balance_lipschitz_above true (first := 2) le_rfl high
    rw [unit 2 (by norm_num)] at bound
    linarith only [bound, low]

def Decay (constant : ℝ) : Prop :=
  ∀ state : ℝ, 2 ≤ state → ∃ count : ℕ, (count : ℝ) + 2 ≤ state ∧
    1 / (count.factorial : ℝ) ≤ constant * exp (-2 * state)

theorem smooth {constant size : ℝ} (positive : 1 ≤ constant) (decay : Decay constant)
    (large : 12 * constant ≤ size) : Smooth profile balance size := by
  have nonneg : 0 ≤ size := by linarith
  have tail (upper : Bool) (state : ℝ) (low : 2 ≤ state) :
      |balance upper state| ≤ size / 4 * exp (-1.01 * state) := by
    obtain ⟨count, high, short⟩ := decay state low
    refine (balance_error upper count high).trans
      ((mul_le_mul_of_nonneg_left short (by norm_num : (0 : ℝ) ≤ 3)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
  refine ⟨unit, tail, ?_, ?_, derivative⟩
  · intro upper state _ odd
    by_cases low : 2 ≤ state
    · refine (tail upper state low).trans ?_
      have small := exp_le_one_iff.mpr (show -1.01 * state ≤ 0 by linarith)
      exact (mul_le_of_le_one_right (by positivity) small).trans (by linarith)
    · have isUpper : upper = true := by cases upper <;> simp_all
      subst upper
      rw [unit state (by linarith), abs_one]
      linarith
  · intro upper first last _ odd order
    exact (balance_lipschitz upper odd order).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr order))

end Jacobsthal.Signed.Boundary.Linear
