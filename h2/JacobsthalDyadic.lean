-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBandMass

@[expose] public section

open Finset Real

namespace Jacobsthal.Signed.Boundary

def block (start : ℕ) : Finset ℕ := (Ioc start (2 * start)).filter Nat.Prime

theorem mem_block {start prime : ℕ} :
    prime ∈ block start ↔ start < prime ∧ prime ≤ 2 * start ∧ prime.Prime := by
  rw [block, mem_filter, mem_Ioc, and_assoc]

private theorem dyadic_index {prime degree : ℕ} (isPrime : prime.Prime) :
    prime ∈ block (2 ^ degree) ↔ Nat.log 2 (prime - 1) = degree := by
  have enough := isPrime.two_le
  rw [mem_block, Nat.log_eq_iff (b := 2) (n := prime - 1) (m := degree)
    (Or.inr ⟨by norm_num, by omega⟩), pow_succ']
  exact ⟨fun ⟨lower, upper, _⟩ => ⟨by omega, by omega⟩,
    fun ⟨lower, upper⟩ => ⟨by omega, by omega, isPrime⟩⟩

private theorem block_logs {start prime : ℕ} (positive : 0 < start) (member : prime ∈ block start) :
    log start ≤ log prime ∧ log prime ≤ log (2 * (start : ℝ)) := by
  obtain ⟨lower, upper, isPrime⟩ := mem_block.mp member
  exact ⟨log_le_log (Nat.cast_pos.mpr positive) (Nat.cast_le.mpr lower.le),
    log_le_log (Nat.cast_pos.mpr isPrime.pos) (by exact_mod_cast upper)⟩

private theorem block_average {start : ℕ} (positive : 0 < start) (pay : ℕ → ℝ)
    (nn : ∀ prime, 0 ≤ pay prime) {price : ℝ} (nonneg : 0 ≤ price)
    (cheap : (∑ prime ∈ block start, 1 / (prime : ℝ) * pay prime) ≤
      (∑ prime ∈ block start, 1 / (prime : ℝ)) * price) :
    (∑ prime ∈ block start, pay prime) ≤ (block start).card * (2 * price) := by
  have startPos : 0 < (start : ℝ) := Nat.cast_pos.mpr positive
  have weights : (∑ prime ∈ block start, 1 / (prime : ℝ)) ≤
      (block start).card * (1 / (start : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ member => div_le_div_of_nonneg_left zero_le_one startPos
      (Nat.cast_le.mpr (mem_block.mp member).1.le)
  calc
    _ ≤ 2 * (start : ℝ) * (∑ prime ∈ block start, 1 / (prime : ℝ) * pay prime) := by
      rw [mul_sum]
      apply sum_le_sum
      intro prime member
      obtain ⟨_, upper, isPrime⟩ := mem_block.mp member
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left (nn prime)
        ((one_le_div (Nat.cast_pos.mpr isPrime.pos)).mpr (by exact_mod_cast upper))
    _ ≤ 2 * (start : ℝ) * ((block start).card * (1 / (start : ℝ)) * price) :=
      mul_le_mul_of_nonneg_left (cheap.trans (mul_le_mul_of_nonneg_right weights nonneg))
        (by positivity)
    _ = (start : ℝ) * (1 / (start : ℝ)) * ((block start).card * (2 * price)) := by ring
    _ = _ := by rw [mul_one_div_cancel startPos.ne', one_mul]

theorem pick_dyadic {height : ℝ} (large : 1000 ≤ height) (pay : ℕ → ℝ)
    (nn : ∀ prime, 0 ≤ pay prime) {mass cap : ℝ} (positive : 0 < mass)
    (low : mass ≤ ∑ prime ∈ band (0.361 * height) (0.364 * height), 1 / (prime : ℝ))
    (bound : (∑ prime ∈ band (0.36 * height) (0.365 * height), 1 / (prime : ℝ) * pay prime) ≤ cap) :
    ∃ start : ℕ, 0.36 * height ≤ log start ∧ log (2 * (start : ℝ)) ≤ 0.365 * height ∧
      (block start).Nonempty ∧ (∑ prime ∈ block start, pay prime) ≤
        (block start).card * (2 * cap / mass) := by
  let inner := band (0.361 * height) (0.364 * height)
  let indices := inner.image (fun prime => Nat.log 2 (prime - 1))
  let parts := fun degree : ℕ => block (2 ^ degree)
  have cover : inner ⊆ indices.biUnion parts := by
    intro prime member
    exact mem_biUnion.mpr ⟨Nat.log 2 (prime - 1), mem_image_of_mem _ member,
      (dyadic_index (mem_band.mp member).1).mpr rfl⟩
  have separate : Set.PairwiseDisjoint (↑indices : Set ℕ) parts := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro first _ second _ ⟨prime, member⟩
    obtain ⟨left, right⟩ := mem_inter.mp member
    have isPrime := (mem_block.mp left).2.2
    exact ((dyadic_index isPrime).mp left).symm.trans ((dyadic_index isPrime).mp right)
  have located (degree : ℕ) (member : degree ∈ indices) :
      0.36 * height ≤ log ((2 ^ degree : ℕ) : ℝ) ∧
      log (2 * ((2 ^ degree : ℕ) : ℝ)) < 0.365 * height ∧ (parts degree).Nonempty := by
    obtain ⟨prime, inside, index⟩ := mem_image.mp member
    obtain ⟨isPrime, above, below⟩ := mem_band.mp inside
    have fits : prime ∈ block (2 ^ degree) := (dyadic_index isPrime).mpr index
    obtain ⟨lower, upper⟩ := block_logs (by positivity) fits
    have step : log (2 * ((2 ^ degree : ℕ) : ℝ)) = log 2 + log ((2 ^ degree : ℕ) : ℝ) :=
      log_mul (by norm_num) (by positivity)
    exact ⟨by linarith only [large, above, upper, step, log_two_lt_d9],
      by linarith only [large, below, lower, step, log_two_lt_d9], ⟨prime, fits⟩⟩
  have contained : indices.biUnion parts ⊆ band (0.36 * height) (0.365 * height) := by
    intro prime member
    obtain ⟨degree, index, fits⟩ := mem_biUnion.mp member
    obtain ⟨above, below, _⟩ := located degree index
    obtain ⟨lower, upper⟩ := block_logs (by positivity) fits
    exact mem_band.mpr ⟨(mem_block.mp fits).2.2, above.trans lower, upper.trans_lt below⟩
  have enough := low.trans (sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ => 1 / (prime : ℝ))
    cover (fun _ _ _ => by positivity))
  have spent := (sum_le_sum_of_subset_of_nonneg (f := fun prime : ℕ => 1 / (prime : ℝ) * pay prime)
    contained (fun prime _ _ => mul_nonneg (by positivity) (nn prime))).trans bound
  rw [sum_biUnion separate] at enough spent
  have nonempty : indices.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at enough
    exact positive.not_ge enough
  have nonneg : 0 ≤ cap := by
    refine le_trans ?_ bound
    exact sum_nonneg fun prime _ => mul_nonneg (by positivity) (nn prime)
  have price := div_nonneg nonneg positive.le
  have total : (∑ degree ∈ indices, ∑ prime ∈ parts degree, 1 / (prime : ℝ) * pay prime) ≤
      ∑ degree ∈ indices, (∑ prime ∈ parts degree, 1 / (prime : ℝ)) * (cap / mass) := by
    rw [← sum_mul]
    refine spent.trans (le_trans ?_ (mul_le_mul_of_nonneg_right enough price))
    rw [mul_comm, div_mul_cancel₀ _ positive.ne']
  obtain ⟨degree, member, cheap⟩ := exists_le_of_sum_le nonempty total
  obtain ⟨above, below, inhabited⟩ := located degree member
  refine ⟨2 ^ degree, above, below.le, inhabited, ?_⟩
  rw [mul_div_assoc]
  exact block_average (by positivity) pay nn price cheap

end Jacobsthal.Signed.Boundary
