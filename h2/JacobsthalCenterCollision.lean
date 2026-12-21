-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCenterPaths

@[expose] public section

open Finset Real Filter

namespace Jacobsthal.Grid

def hitsPrime (residue : ℕ → ℕ) (prime : ℕ) (center : ℚ) : Prop :=
  center.num ≡ (center.den : ℤ) * residue prime [ZMOD prime]

private def crossDiff (left right : ℚ) : ℤ :=
  left.num * right.den - right.num * left.den

private theorem cross_bound {root : ℕ} {left right : ℚ} (large : 2 ≤ log root)
    (first : short root left) (second : short root right) :
    ((crossDiff left right).natAbs : ℝ) ≤ 2 * (root : ℝ) ^ 4 := by
  have rootPos := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg root)).mp
    (show 0 < log root by linarith only [large]))
  have scale : exp (log root ^ (0.04 : ℝ)) ≤ root := by
    refine (exp_le_exp.mpr (rpow_le_self_of_one_le (by linarith only [large])
      (by norm_num))).trans_eq (exp_log rootPos)
  have term {source target : ℚ} (sourceShort : short root source) (targetShort : short root target) :
      |(source.num : ℝ) * target.den| ≤ (root : ℝ) ^ 4 := by
    have num : |(source.num : ℝ)| ≤ (root : ℝ) * root * root :=
      sourceShort.2.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (sourceShort.1.trans scale) rootPos.le)
        scale (exp_pos _).le (by positivity))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (target.den : ℝ) from Nat.cast_nonneg _)]
    refine (mul_le_mul num (targetShort.1.trans scale) (Nat.cast_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  simp only [crossDiff, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [sub_eq_add_neg, two_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add (term first second) (term second first)

private theorem cross_dvd {left right : ℚ} {residue : ℕ → ℕ} {prime : ℕ}
    (first : hitsPrime residue prime left) (second : hitsPrime residue prime right) :
    prime ∣ (crossDiff left right).natAbs := by
  have leftCong := Int.ModEq.mul_right (right.den : ℤ) first
  have rightCong := Int.ModEq.mul_right (left.den : ℤ) second
  rw [show (right.den : ℤ) * residue prime * left.den =
      (left.den : ℤ) * residue prime * right.den by ring] at rightCong
  exact Int.natCast_dvd.mp (rightCong.trans leftCong.symm).dvd

theorem short_collision : ∀ᶠ root : ℕ in atTop,
    ∀ left right : ℚ, short root left → short root right → left ≠ right →
      ∀ residue : ℕ → ℕ, ∀ primes : Finset ℕ,
        (∀ prime ∈ primes, prime.Prime ∧ 0.15 * log root ≤ log prime ∧
          hitsPrime residue prime left ∧ hitsPrime residue prime right) → primes.card ≤ 30 := by
  filter_upwards [log_budget_limit.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with root large positive left right first second different residue primes valid
  have nonzero : (crossDiff left right).natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    intro zero
    unfold crossDiff at zero
    apply different
    rw [← Rat.num_divInt_den left, ← Rat.num_divInt_den right]
    exact (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr left.den_nz)
      (Int.natCast_ne_zero.mpr right.den_nz)).mpr (sub_eq_zero.mp zero)
  have inside : primes ⊆ (crossDiff left right).natAbs.primeFactors := by
    intro prime member
    obtain ⟨isPrime, _, firstHit, secondHit⟩ := valid prime member
    exact isPrime.mem_primeFactors (cross_dvd firstHit secondHit) nonzero
  have divides := (prod_dvd_prod_of_subset _ _ (fun prime => prime) inside).trans
    (Nat.prod_primeFactors_dvd (crossDiff left right).natAbs)
  have bound : ((∏ prime ∈ primes, prime : ℕ) : ℝ) ≤ 2 * (root : ℝ) ^ 4 :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides)).trans
      (cross_bound large first second)
  have prodPos : 0 < ∏ prime ∈ primes, prime :=
    prod_pos fun prime member => (valid prime member).1.pos
  have lower : (primes.card : ℝ) * (0.15 * log root) ≤ log (∏ prime ∈ primes, prime : ℕ) := by
    rw [Nat.cast_prod, log_prod (fun prime member =>
      (Nat.cast_pos.mpr (valid prime member).1.pos).ne')]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := primes) fun prime member => (valid prime member).2.1)
  have estimate := lower.trans (log_le_log (Nat.cast_pos.mpr prodPos) bound)
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at estimate
  by_contra! exceeds
  have many : (31 : ℝ) ≤ primes.card := by exact_mod_cast (show 31 ≤ primes.card by omega)
  have cost := mul_le_mul_of_nonneg_right many (show 0 ≤ 0.15 * log root by linarith only [large])
  linarith only [estimate, large, cost, log_two_lt_d9]

end Jacobsthal.Grid
