/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde
-/

-- Adapted for Lean 4.34.1 from Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

module

public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Tactic.IntervalCases

public section

open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
open scoped Nat.Prime

namespace Nat

/-
Copyright (c) 2022 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Patrick Stevens, Thomas Browning
-/
-- Lemma backported from Mathlib.Data.Nat.Choose.Factorization.
lemma factorization_add_factorization_choose_le_log {p k n : ℕ} (lk : k ≤ n) :
    k.factorization p + (n.choose k).factorization p ≤ Nat.log p n := by
  by_cases! pp : ¬p.Prime
  · simp [factorization_eq_zero_of_not_prime _ pp]
  by_cases! nk : k = 0
  · simp [nk]
  have dj : Disjoint {i ∈ Ico 1 (Nat.log p n + 1) | p ^ i ∣ k}
      {i ∈ Ico 1 (Nat.log p n + 1) | p ^ i ≤ k % p ^ i + (n - k) % p ^ i} := by
    simp only [Finset.disjoint_right, Finset.mem_filter, dvd_iff_mod_eq_zero]
    intro i
    have := mod_lt (n - k) (pow_pos pp.pos i)
    lia
  rw [factorization_choose pp lk (lt_add_one _), factorization_eq_card_pow_dvd_of_lt pp nk.pos
    (lk.trans_lt (lt_pow_succ_log_self pp.one_lt n)), ← card_union_of_disjoint dj]
  conv_rhs => rw [← (Nat.log p n).add_one_sub_one, ← card_Ico]
  exact card_le_card (by grind)

/-
Copyright (c) 2021 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Stevens, Thomas Browning
-/
-- Lemma backported from Mathlib.Data.Nat.Choose.Central.
lemma four_pow_le_add_one_mul_choose (n : ℕ) : 4 ^ n ≤ (n + 1) * (2 * n + 1).choose n :=
  (four_pow_le_two_mul_add_one_mul_centralBinom n).trans_eq (by
    rw [centralBinom, add_one_mul_choose_eq, choose_symm_half, mul_comm])

lemma lcmUpto_dvd_lcmUpto {m n : ℕ} (h : m ≤ n) : lcmUpto m ∣ lcmUpto n :=
  Finset.lcm_dvd fun _ _ ↦ dvd_lcm (by grind)

end Nat

namespace Chebyshev

lemma mul_choose_dvd_lcmUpto {n k : ℕ} (nk : k ≠ 0) (lk : k ≤ n) : k * n.choose k ∣ lcmUpto n := by
  rw [← factorization_prime_le_iff_dvd (mul_ne_zero nk (choose_ne_zero lk)) (lcmUpto_ne_zero n)]
  intro p pp
  rw [factorization_lcmUpto n pp, factorization_mul nk (choose_ne_zero lk), Finsupp.add_apply]
  exact factorization_add_factorization_choose_le_log lk

lemma mul_mul_choose_dvd_lcmUpto {n : ℕ} (hn : n ≠ 0) :
    n * (n + 1) * (2 * n + 1).choose n ∣ lcmUpto (2 * n + 1) := by
  have co : n.Coprime (n + 1) := by simp [Coprime]
  rw [← co.lcm_eq_mul, ← lcm_mul_right]
  apply Nat.lcm_dvd (mul_choose_dvd_lcmUpto hn (by lia))
  rw [← choose_symm_half]
  apply mul_choose_dvd_lcmUpto <;> lia

lemma mul_four_pow_le_lcmUpto {n : ℕ} (hn : n ≠ 0) : n * 4 ^ n ≤ lcmUpto (2 * n + 1) := by
  grw [four_pow_le_add_one_mul_choose, ← mul_assoc]
  exact le_of_dvd (lcmUpto_pos _) (mul_mul_choose_dvd_lcmUpto hn)

theorem two_pow_le_lcmUpto {n : ℕ} (hn : 7 ≤ n) : 2 ^ n ≤ lcmUpto n := by
  have p2 (k) : 2 ^ (2 * k) = 4 ^ k := by simp [pow_mul]
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · obtain rfl | gk : k = 4 ∨ 4 ≤ k - 1 := by lia
    · decide
    · nth_grw 1 [p2, ← k.sub_one_add_one (by lia), pow_succ', gk, mul_four_pow_le_lcmUpto (by lia)]
      exact le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto (by lia))
  · grw [pow_succ', p2, ← mul_four_pow_le_lcmUpto (by lia)]
    exact Nat.mul_le_mul_right _ (by lia)


/-- Chebyshev's bound `∑ i < N, Λ i ≤ c N` with an explicit constant. -/
theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

lemma psi_ge_of_seven_le {n : ℕ} (hn : 7 ≤ n) : n * log 2 ≤ ψ n := by
  rw [psi_eq_log_lcmUpto, ← log_pow 2]
  exact log_le_log (by positivity) <| mod_cast two_pow_le_lcmUpto hn

open Asymptotics Filter in
/-- Prime powers contribute a sublinear error to the Chebyshev functions. -/
theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  refine (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact fun h ↦ (hx.ne' h).elim)).mpr ?_
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (1 : ℝ) / Real.sqrt x = Real.sqrt x / x
  rw [div_eq_div_iff (Real.sqrt_pos.mpr hx).ne' hx.ne', one_mul, ← sq, Real.sq_sqrt hx.le]

open Asymptotics Filter in
/-- Restricting to any predicate preserves the sublinear error from prime powers. -/
theorem isLittleO_sum_vonMangoldt_with_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with P n, Λ n) -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' (.of_forall fun x ↦ ?_)).trans_isLittleO isLittleO_psi_sub_theta_id
  rw [Pi.sub_apply, norm_of_nonneg (sub_nonneg.mpr (theta_le_psi x)),
    psi_sub_theta_eq_sum_not_prime]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  split_ifs <;> simp [*, vonMangoldt_apply_prime, abs_of_nonneg]

open Asymptotics Filter

lemma pi_ge_of_four_le {n : ℕ} (hn : 4 ≤ n) : n * log 2 / log n ≤ π n := by
  rw [div_le_iff₀ (log_pos (mod_cast (by lia)))]
  by_cases! hn' : 7 ≤ n
  · grw [psi_ge_of_seven_le hn', ← psi_le_primeCounting_mul_log]
  rw [← exp_le_exp]
  iterate 2 rw [mul_comm, exp_mul, exp_log (by positivity)]
  norm_cast
  decide +revert

/-- Replacing the logarithm of each prime by `log x` gives a sublinear error. -/
theorem isLittleO_primeCounting_mul_log_sub_theta :
    (fun x ↦ π ⌊x⌋₊ * log x - θ x) =o[atTop] id := by
  refine (integral_theta_div_log_sq_isLittleO.mul_isBigO (isBigO_refl log atTop)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2]
    grind [primeCounting_eq_theta_div_log_add_integral, Real.log_pos]
  · filter_upwards [eventually_gt_atTop 1] with x hx
    grind [log_pos hx]

/-- Restricting to any predicate preserves the sublinear error from replacing `log p`
by `log x`. -/
theorem isLittleO_card_prime_with_mul_log_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ P p} : ℝ) * log x -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' ?_).trans_isLittleO isLittleO_primeCounting_mul_log_sub_theta
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hnonneg (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) : 0 ≤ log x - log n :=
    sub_nonneg.mpr (log_le_log (mod_cast (mem_Ioc.mp hn).1)
      ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hn).2))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, Real.norm_of_nonneg <| sum_nonneg <| by grind]
  calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, _ :=
      sum_le_sum_of_subset_of_nonneg (by grind) (by grind)
    _ = π ⌊x⌋₊ * log x - θ x := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← primesLE_eq_filter_Ioc_zero,
        primesLE_card_eq_primeCounting, theta_eq_sum_primesLE]
    _ ≤ _ := le_norm_self _

end Chebyshev
