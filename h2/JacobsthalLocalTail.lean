-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCoefficient
public import JacobsthalIntersectionSize
public import H2ANT.PrimeDistribution.Chebyshev

@[expose] public section

open Finset Real Filter H2ANT.PrimeDistribution
open scoped Topology

noncomputable section

namespace Jacobsthal.Page

def massTail (primes : Finset ℕ) (order : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ order * exp (4 * ∑ prime ∈ primes, (prime : ℝ)⁻¹)

private theorem density_scaled (family : Family) {width value prime : ℕ} {data : EndData}
    {residue : ℕ → ℕ} (listed : prime ∈ active data width residue value) :
    0 ≤ (family.profile data width residue).density value prime * 2 ∧
    (family.profile data width residue).density value prime * 2 ≤ 4 * (prime : ℝ)⁻¹ := by
  have high : (2 : ℝ) ≤ prime := by exact_mod_cast (active_prime listed).two_le
  have positive : 0 < (prime : ℝ) := by linarith only [high]
  rcases mem_union.mp listed with factor | allowed
  · rw [family.density_of_divides _ _ _ _ _ (Nat.dvd_of_mem_primeFactors factor)]
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_le_div_iff₀ positive positive]
    linarith only [high]
  · rw [family.density_of_pool _ _ _ _ _ (mem_filter.mp allowed)]
    have valid : 0 < (prime : ℝ) - 1 := by linarith only [high]
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_le_div_iff₀ valid positive]
    linarith only [high]

theorem local_tail (family : Family) {width value : ℕ} {data : EndData} {residue : ℕ → ℕ}
    (positive : 0 < data.denominator) (order : ℕ) :
    (∑ part ∈ (active data width residue value).powerset with order ≤ part.card,
      localWeight data part) ≤ massTail (active data width residue value) order := by
  let primes := active data width residue value
  rw [massTail, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ ∑ part ∈ primes.powerset with order ≤ part.card,
        ∏ prime ∈ part, 4 * (prime : ℝ)⁻¹ := by
      refine sum_le_sum fun part member => ?_
      obtain ⟨belongs, enough⟩ := mem_filter.mp member
      have inside : part ⊆ active data width residue value := mem_powerset.mp belongs
      calc
        _ ≤ localWeight data part * 2 ^ part.card := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) enough)
          unfold localWeight
          positivity
        _ = ∏ prime ∈ part, (family.profile data width residue).density value prime * 2 := by
          rw [localWeight, intersectionMod, prod_mul_distrib, prod_const,
            family.intersection_density positive inside]
        _ ≤ _ := prod_le_prod₀ (fun _ listed => (density_scaled family (inside listed)).1)
          (fun _ listed => (density_scaled family (inside listed)).2)
    _ ≤ ∑ part ∈ primes.powerset, ∏ prime ∈ part, 4 * (prime : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun _ _ => by positivity
    _ ≤ _ := by
      rw [← prod_one_add, mul_sum]
      exact prod_one_add_le_exp_sum primes fun _ => by positivity

theorem active_reciprocal {width value : ℕ} {data : EndData} {residue : ℕ → ℕ}
    (params : data.LayerParams width residue (law data width residue)) (low : data.low ≤ width) :
    (∑ prime ∈ active data width residue value, (prime : ℝ)⁻¹) ≤
      log (log width) + (meisselMertensConstant + 2 * mertensOneBound) := by
  have positive := zero_lt_one.trans_le params.large
  have high : (2 : ℝ) ≤ width := by
    linarith only [params.high, add_one_le_exp (log width), exp_log positive]
  have included : active data width residue value ⊆ Nat.primesLE width := by
    intro prime listed
    exact Nat.mem_primesLE.mpr ⟨(active_small params listed).trans low, active_prime listed⟩
  refine (sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ => (prime : ℝ)⁻¹)
    included (fun _ _ _ => by positivity)).trans ?_
  have estimate := (abs_le.mp (abs_mertens_two_sub_le high)).2
  rw [Nat.floor_natCast] at estimate
  have charge := div_le_self (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) mertensOneBound_pos.le)
    (show 1 ≤ log width by linarith only [params.high])
  linarith only [estimate, charge]

theorem massTail_small : ∀ᶠ width : ℕ in atTop,
    ∀ (data : EndData) (residue : ℕ → ℕ) (value : ℕ), data.Parameters width →
      massTail (active data width residue value) (cutOrder width) ≤
        exp (-0.2 * log width ^ (0.06 : ℝ)) := by
  have grows : Tendsto (fun width : ℕ => log width ^ (0.06 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.06)).comp log_budget_limit
  have comparison : Tendsto (fun width : ℕ => log (log width) / log width ^ (0.06 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.06)).tendsto_div_nhds_zero.comp
      log_budget_limit
  filter_upwards [log_budget_limit.eventually_ge_atTop 16, eventually_ge_atTop 1,
    comparison.eventually_le_const (by norm_num : (0 : ℝ) < 0.05),
    grows.eventually_ge_atTop (10 * (4 * (meisselMertensConstant + 2 * mertensOneBound) + 1))]
    with width high large small enough data residue value shape
  have params : data.LayerParams width residue (law data width residue) :=
    ⟨shape.toGeometry, shape.reduced, by exact_mod_cast large, rfl, pool_iff data width residue, high⟩
  have one : 1 ≤ log width := by linarith only [high]
  have low : data.low ≤ width := by
    rw [shape.low_eq]
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.floor_le (exp_pos _).le).trans ?_
    have bound := rpow_le_rpow_of_exponent_le one (by norm_num : (0.1 : ℝ) ≤ 1)
    rw [rpow_one] at bound
    exact (exp_le_exp.mpr bound).trans_eq (exp_log (zero_lt_one.trans_le params.large))
  have total := active_reciprocal (value := value) params low
  have slow : log (log width) ≤ 0.05 * log width ^ (0.06 : ℝ) :=
    (div_le_iff₀ (rpow_pos_of_pos (zero_lt_one.trans_le one) _)).mp small
  have rounded : log width ^ (0.06 : ℝ) < (cutOrder width : ℝ) + 1 := Nat.lt_floor_add_one _
  have factor := mul_le_mul_of_nonneg_left
    (show (0.5 : ℝ) ≤ log 2 by linarith only [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) (cutOrder width))
  rw [massTail, show (1 : ℝ) / 2 = exp (-log 2) by rw [exp_neg, exp_log (by norm_num), one_div],
    ← exp_nat_mul, ← exp_add, exp_le_exp, mul_neg]
  linarith only [total, slow, rounded, factor, enough]

end Jacobsthal.Page
