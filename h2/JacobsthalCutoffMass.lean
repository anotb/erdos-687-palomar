-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalHinge
public import H2ANT.PrimeDistribution.PrimeNumberTheorem

@[expose] public section

open Real Finset Filter H2ANT.PrimeDistribution
open scoped Topology

noncomputable section

namespace Jacobsthal.Character.Law

theorem credit_step (law : Law) {prime : ℕ} (isPrime : prime.Prime) (fresh : prime ∉ law.pool)
    {level : ℝ} (cut : law.cutoff = ⌊exp level⌋₊) :
    law.credit level - 4 * log prime / prime ≤ (law.extend isPrime).credit level := by
  have logPos := log_pos (show 1 < (prime : ℝ) by exact_mod_cast isPrime.one_lt)
  obtain ⟨count, high⟩ := exists_nat_gt (level / log prime)
  rw [div_lt_iff₀ logPos] at high
  have cost : 0 ≤ 4 * log prime / prime := by positivity
  refine le_trans ?_ (credit_pairs isPrime fresh cut count)
  have total := mul_le_mul_of_nonneg_right law.total_le cost
  rw [one_mul] at total
  refine (sub_le_sub_left total (law.credit level)).trans ?_
  rw [credit, sum_mul, ← sum_sub_distrib]
  apply sum_le_sum
  intro value member
  have low : (1 : ℝ) ≤ value := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_filter.mp member).2.1
  have fit : log value ≤ level := by
    rw [log_le_iff_le_exp (zero_lt_one.trans_le low)]
    have inside := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp member).1)
    rw [cut] at inside
    exact (Nat.le_floor_iff (exp_pos _).le).mp inside
  rw [← mul_sub, max_eq_right (sub_nonneg.mpr fit)]
  exact mul_le_mul_of_nonneg_left (atom_hinge isPrime (count := count)
    (by linarith only [high, logPos, log_nonneg low] :
      level - log value ≤ ((count : ℝ) + 1) * log prime)) (mass_nonneg _ _)

theorem credit_lower {level : ℝ} (positive : 0 ≤ level) (law : Law) (cut : law.cutoff = ⌊exp level⌋₊) :
    level - (∑ prime ∈ law.pool, 4 * log prime / prime) ≤ law.credit level := by
  rcases law with ⟨pool, valid, cutoff⟩
  change cutoff = _ at cut
  subst cutoff
  induction pool using Finset.induction_on with
  | empty =>
    let initial : Law := ⟨∅, valid, ⌊exp level⌋₊⟩
    have one : 1 ∈ initial.samples := by
      have inside : 1 ≤ ⌊exp level⌋₊ := Nat.le_floor (by simpa using one_le_exp positive)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le inside), one_ne_zero, by simp⟩
    change level - (∑ prime ∈ (∅ : Finset ℕ), 4 * log prime / prime) ≤ initial.credit level
    rw [sum_empty, sub_zero, credit]
    refine le_trans ?_ (single_le_sum
      (f := fun value => initial.mass value * max 0 (level - log value))
      (fun _ _ => mul_nonneg (mass_nonneg _ _) (le_max_left ..)) one)
    simp [initial, mass, positive]
  | @insert prime pool fresh previous =>
    have isPrime := valid prime (mem_insert_self _ _)
    have remaining : ∀ other ∈ pool, Nat.Prime other := fun other member =>
      valid other (mem_insert_of_mem member)
    let prior : Law := ⟨pool, remaining, ⌊exp level⌋₊⟩
    change level - (∑ other ∈ insert prime pool, 4 * log other / other) ≤
      (prior.extend isPrime).credit level
    rw [sum_insert fresh, add_comm, ← sub_sub]
    exact (sub_le_sub_right (previous remaining) _).trans
      (credit_step prior isPrime fresh rfl)

theorem sample_lower {level : ℝ} (positive : 0 < level) (law : Law) (cut : law.cutoff = ⌊exp level⌋₊)
    {height : ℝ} (high : 0 ≤ height) (small : ∀ prime ∈ law.pool, prime ≤ ⌊exp height⌋₊) :
    1 - 4 * (height + mertensOneBound) / level ≤ ∑ value ∈ law.samples, law.mass value := by
  have included : law.pool ⊆ Nat.primesLE ⌊exp height⌋₊ :=
    fun prime member => Nat.mem_primesLE.mpr ⟨small prime member, law.primality prime member⟩
  have slope := (abs_le.mp (abs_mertens_one_sub_log_le (one_le_exp high))).2
  rw [log_exp] at slope
  have reduced : ∑ prime ∈ law.pool, log prime / prime ≤ height + mertensOneBound := by
    refine (sum_le_sum_of_subset_of_nonneg included ?_).trans (by linarith only [slope])
    intro prime member _
    have pos : 1 ≤ (prime : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE member).pos
    exact div_nonneg (log_nonneg pos) (by positivity)
  have total : law.credit level ≤ (∑ value ∈ law.samples, law.mass value) * level := by
    rw [credit, sum_mul]
    apply sum_le_sum
    intro value member
    have low : (1 : ℝ) ≤ value := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_filter.mp member).2.1
    exact mul_le_mul_of_nonneg_left (max_le positive.le (sub_le_self _ (log_nonneg low)))
      (mass_nonneg _ _)
  have bound := (credit_lower positive.le law cut).trans total
  simp only [mul_div_assoc, ← mul_sum] at bound
  rw [sub_le_comm, le_div_iff₀ positive]
  linarith only [bound, reduced]

theorem sample_limit {laws : ℕ → Law} {height : ℕ → ℝ} (grows : Tendsto height atTop atTop)
    (shape : ∀ᶠ index in atTop, (laws index).cutoff = ⌊exp (height index ^ 2)⌋₊ ∧
      ∀ prime ∈ (laws index).pool, prime ≤ ⌊exp (height index)⌋₊) :
    Tendsto (fun index => ∑ value ∈ (laws index).samples, (laws index).mass value) atTop (𝓝 1) := by
  have tends : Tendsto (fun index => 8 / height index) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grows
  have lower := (tendsto_const_nhds (x := (1 : ℝ))).sub tends
  rw [sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_
    (Eventually.of_forall fun index => (laws index).total_le)
  filter_upwards [shape, grows.eventually_gt_atTop 0, grows.eventually_ge_atTop mertensOneBound]
    with index both positive large
  refine le_trans ?_ (sample_lower (sq_pos_of_pos positive) _ both.1 positive.le both.2)
  exact sub_le_sub_left (by
    rw [sq, div_le_div_iff₀ (by positivity) positive]
    nlinarith only [mul_le_mul_of_nonneg_right large positive.le]) _

end Jacobsthal.Character.Law
