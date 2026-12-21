-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCenterCollision

@[expose] public section

open Finset Real Filter
open scoped Classical

namespace Jacobsthal.Grid

private theorem ambiguous_small {constant epsilon : ℝ} (pos : 0 < constant) (error : 0 < epsilon) :
    ∀ᶠ root : ℕ in atTop, exp (exp (0.03 * log (log root))) ^ 2 * 30 *
      (constant / exp (0.15 * log root)) < epsilon := by
  filter_upwards [log_budget_limit.eventually_gt_atTop 0,
    loglog_budget_limit.eventually_ge_atTop 100,
    log_budget_limit.eventually_gt_atTop (10 * (log (30 * constant) - log epsilon))]
    with root positive large enough
  have factor : 40 ≤ exp (0.97 * log (log root)) := by
    linarith only [large, add_one_le_exp (0.97 * log (log root))]
  have gap : 40 * exp (0.03 * log (log root)) ≤ log root := by
    refine (mul_le_mul_of_nonneg_right factor (exp_pos _).le).trans_eq ?_
    rw [← exp_add, show 0.97 * log (log root) + 0.03 * log (log root) = log (log root) by ring,
      exp_log positive]
  calc
    _ = exp (exp (0.03 * log (log root))) ^ 2 * (30 * constant) /
        exp (0.15 * log root) := by ring
    _ < epsilon := by
      rw [← log_lt_log_iff (by positivity) error, log_div (by positivity) (by positivity),
        log_exp, log_mul (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat]
      linarith only [gap, enough]

theorem ambiguous_mass {constant : ℝ} (pos : 0 < constant) {epsilon : ℝ} (error : 0 < epsilon) :
    ∀ᶠ root : ℕ in atTop, ∀ (residue : ℕ → ℕ) (pool : Finset ℚ),
      (pool.card : ℝ) ≤ exp (exp (0.03 * log (log root))) →
      (∀ center ∈ pool, short root center) →
      ∀ band : Finset ℕ, (∀ prime ∈ band, prime.Prime ∧ 0.15 * log root ≤ log prime) →
      ∀ law : Paths.Law (↥band), (∀ prime : ↥band, law.weight prime ≤ constant / (prime.val : ℝ)) →
        law.prob (Paths.ambiguous (fun (prime : ↥band) (center : ↥pool) =>
          hitsPrime residue prime.val center.val)) < epsilon := by
  filter_upwards [short_collision, ambiguous_small pos error]
    with root collisions small residue pool size compact band valid law atoms
  let aligned (prime : ↥band) (center : ↥pool) := hitsPrime residue prime.val center.val
  let chosen := univ.filter (Paths.ambiguous aligned)
  let shared (pair : ℚ × ℚ) : Finset ℕ :=
    if pair.1 = pair.2 then ∅ else
      band.filter fun prime => hitsPrime residue prime pair.1 ∧ hitsPrime residue prime pair.2
  have few (pair : ℚ × ℚ) (member : pair ∈ pool ×ˢ pool) : (shared pair).card ≤ 30 := by
    unfold shared
    split
    · simp
    · rename_i different
      obtain ⟨first, second⟩ := mem_product.mp member
      apply collisions _ _ (compact _ first) (compact _ second) different residue
      intro prime present
      obtain ⟨belongs, both⟩ := mem_filter.mp present
      exact ⟨(valid prime belongs).1, (valid prime belongs).2, both⟩
  have count : chosen.card ≤ pool.card ^ 2 * 30 := by
    calc
      _ ≤ ((pool ×ˢ pool).biUnion shared).card := by
        refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro prime member
        obtain ⟨left, right, first, second, different⟩ := (mem_filter.mp member).2
        refine mem_biUnion.mpr ⟨(left.val, right.val), mem_product.mpr
          ⟨left.property, right.property⟩, ?_⟩
        have distinct : left.val ≠ right.val := fun same => different (Subtype.ext same)
        simp only [shared, ite_eq_right distinct]
        exact mem_filter.mpr ⟨prime.property, first, second⟩
      _ ≤ ∑ pair ∈ pool ×ˢ pool, (shared pair).card := card_biUnion_le
      _ ≤ ∑ _pair ∈ pool ×ˢ pool, 30 := sum_le_sum few
      _ = _ := by simp [sq]
  have bounded : (chosen.card : ℝ) ≤ exp (exp (0.03 * log (log root))) ^ 2 * 30 := by
    refine (Nat.cast_le.mpr count).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) size 2) (by norm_num)
  change law.prob (Paths.ambiguous aligned) < epsilon
  rw [Paths.Law.prob, ← sum_filter]
  calc
    _ ≤ ∑ _prime ∈ chosen, constant / exp (0.15 * log root) := by
      refine sum_le_sum fun prime _ => (atoms prime).trans ?_
      obtain ⟨isPrime, above⟩ := valid prime.val prime.property
      exact div_le_div_of_nonneg_left pos.le (exp_pos _)
        ((le_log_iff_exp_le (Nat.cast_pos.mpr isPrime.pos)).mp above)
    _ < epsilon := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right bounded (by positivity)).trans_lt small

end Jacobsthal.Grid
