-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCharacter

@[expose] public section

open Real Finset

namespace Jacobsthal.Character

private theorem atom_linear_sum {prime : ℕ} (isPrime : prime.Prime)
    (count : ℕ) (budget tick : ℝ) :
    (∑ power ∈ range (count + 1), atom prime power * (budget - (power : ℝ) * tick)) =
      budget - (prime : ℝ) / ((prime : ℝ) - 1) ^ 2 * tick +
        (1 / (prime : ℝ)) ^ count / ((prime : ℝ) - 1) *
          (((count : ℝ) + 1) * tick - budget + tick / ((prime : ℝ) - 1)) := by
  have lower : (2 : ℝ) ≤ prime := by exact_mod_cast isPrime.two_le
  have positive : (0 : ℝ) < prime := by linarith only [lower]
  have above : 0 < (prime : ℝ) - 1 := by linarith only [lower]
  induction count with
  | zero =>
    rw [sum_range_one, atom, ite_eq_left rfl, Nat.cast_zero, pow_zero]
    field_simp
    ring
  | succ count previous =>
    rw [sum_range_succ, previous, atom, ite_eq_right (Nat.succ_ne_zero _), Nat.cast_succ]
    simp only [pow_succ]
    generalize (1 / (prime : ℝ)) ^ count = factor
    field_simp
    ring

theorem atom_hinge {prime : ℕ} (isPrime : prime.Prime) {count : ℕ} {budget : ℝ}
    (high : budget ≤ ((count : ℝ) + 1) * Real.log prime) :
    budget - 4 * Real.log prime / prime ≤
      ∑ power ∈ Finset.range (count + 1),
        atom prime power * max 0 (budget - (power : ℝ) * Real.log prime) := by
  have lower : (2 : ℝ) ≤ prime := by exact_mod_cast isPrime.two_le
  have positive : (0 : ℝ) < prime := by linarith only [lower]
  have above : 0 < (prime : ℝ) - 1 := by linarith only [lower]
  have tick : 0 ≤ log prime := log_nonneg (by linarith only [lower])
  have moment : (prime : ℝ) / ((prime : ℝ) - 1) ^ 2 ≤ 4 / (prime : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos above 2) positive]
    linarith only [lower, sq_nonneg ((prime : ℝ) - 2)]
  calc
    _ ≤ budget - (prime : ℝ) / ((prime : ℝ) - 1) ^ 2 * log prime := by
      rw [← div_mul_eq_mul_div]
      linarith only [mul_le_mul_of_nonneg_right moment tick]
    _ ≤ ∑ power ∈ range (count + 1), atom prime power * (budget - (power : ℝ) * log prime) := by
      rw [atom_linear_sum isPrime]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (add_nonneg (sub_nonneg.mpr high) (div_nonneg tick above.le)))
    _ ≤ _ := sum_le_sum fun power _ =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (atom_nonneg isPrime power)

end Jacobsthal.Character
