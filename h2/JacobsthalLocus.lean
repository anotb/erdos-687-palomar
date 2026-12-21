-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalLineFamily
public import JacobsthalLocusCost

@[expose] public section

open Finset Real
open scoped Polynomial.Bivariate

noncomputable section

namespace Jacobsthal.Interpolation

open Signed.Boundary

def orderAt (start : ℕ) (rate : ℝ) := ⌊(start : ℝ) / rate ^ 4⌋₊

private theorem degree_bounds {start : ℕ} {rate : ℝ} (pos : 0 < rate)
    (room : rate ^ 4 ≤ start) :
    (start : ℝ) ≤ ((orderAt start rate : ℝ) + 1) * rate ^ 4 ∧
    ((orderAt start rate : ℝ) + 1) * rate ^ 4 ≤ 2 * start := by
  have low := (div_le_iff₀ (by positivity : 0 < rate ^ 4)).mp
    (Nat.lt_floor_add_one ((start : ℝ) / rate ^ 4)).le
  have high := (le_div_iff₀ (by positivity : 0 < rate ^ 4)).mp
    (Nat.floor_le (show 0 ≤ (start : ℝ) / rate ^ 4 by positivity))
  exact ⟨low, by unfold orderAt; linarith only [room, high]⟩

private theorem size_cost {start order height count side : ℕ}
    (heightPos : 0 < height) (topPos : 1 ≤ log side)
    (upper : log (2 * (start : ℝ)) ≤ log side)
    (small : height ^ ((order + 1) ^ 2) ≤ (2 * start) ^ (count * (2 * order + 1))) :
    ((order : ℝ) + 1) ^ 2 * log height ≤ count * (2 * ((order : ℝ) + 1)) * log side := by
  have estimate := log_le_log (Nat.cast_pos.mpr (Nat.pow_pos heightPos) :
    0 < ((height ^ ((order + 1) ^ 2) : ℕ) : ℝ)) (Nat.cast_le.mpr small)
  push_cast at estimate
  rw [log_pow, log_pow] at estimate
  push_cast at estimate
  refine estimate.trans ((mul_le_mul_of_nonneg_left upper (by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg count)) (by linarith)

theorem force_zero {start order height count side : ℕ} {primes : Finset ℕ} {rate : ℝ}
    (large : 100 ≤ rate) (topPos : 1 ≤ log side) (small : 100 * log side ≤ rate)
    (above : 1 ≤ log start) (upper : log (2 * (start : ℝ)) ≤ log side)
    (room : rate ^ 4 ≤ start) (degree : order = orderAt start rate)
    (many : 100 * (start : ℝ) ≤ rate * (block start).card)
    (few : (count : ℝ) ≤ 2 * (start : ℝ) * (block start).card / rate ^ 100)
    (cost : height ^ ((order + 1) ^ 2) ≤ (2 * start) ^ (count * (2 * order + 1)))
    (inside : primes ⊆ block start) (common : ((block start).card : ℝ) / rate ^ 2 ≤ primes.card) :
    (order + 1) ^ 2 * (height * side ^ (2 * order)) < ∏ prime ∈ primes, prime := by
  have pos : 0 < rate := by linarith
  have startPos : 0 < (start : ℝ) := lt_of_lt_of_le (by positivity) room
  have sidePos : 0 < (side : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg side)).mp (by linarith only [topPos]))
  have mass : 0 < ((block start).card : ℝ) :=
    pos_of_mul_pos_right ((mul_pos (by norm_num) startPos).trans_le many) pos.le
  have valid (prime : ℕ) (member : prime ∈ primes) := (mem_block.mp (inside member)).2.2
  have prodPos : 0 < ∏ prime ∈ primes, prime := prod_pos fun prime member => (valid prime member).pos
  by_cases zero : height = 0
  · simpa only [zero, zero_mul, mul_zero] using prodPos
  have heightPos := Nat.pos_of_ne_zero zero
  have sidePositive : 0 < side := Nat.cast_pos.mp sidePos
  have lower : ((block start).card : ℝ) / rate ^ 2 ≤ log (∏ prime ∈ primes, prime : ℕ) := by
    rw [Nat.cast_prod, log_prod (fun prime member => (Nat.cast_pos.mpr (valid prime member).pos).ne')]
    refine common.trans ?_
    calc
      _ = ∑ _prime ∈ primes, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun _ member =>
        above.trans (log_le_log startPos (Nat.cast_le.mpr (mem_block.mp (inside member)).1.le))
  have bounds := degree_bounds pos room
  rw [← degree] at bounds
  have budget := locus_cost large mass (by linarith [Nat.cast_nonneg (α := ℝ) order] :
    1 ≤ (order : ℝ) + 1) (Nat.cast_nonneg count) small topPos many bounds.1 bounds.2 few
      (size_cost heightPos topPos upper cost)
  apply Nat.cast_lt (α := ℝ) |>.mp
  refine (log_lt_log_iff (by positivity) (Nat.cast_pos.mpr prodPos)).mp ?_
  refine lt_of_le_of_lt ?_ (budget.trans_le lower)
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_mul (Nat.cast_pos.mpr heightPos).ne' (by positivity), log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < (order : ℝ) + 1 by positivity), topPos]

theorem common_locus {start side : ℕ} {rate : ℝ} (original : ℕ → ℕ) (slopes : ℕ → Finset ℕ)
    (large : 100 ≤ rate) (topPos : 1 ≤ log side) (small : 100 * log side ≤ rate)
    (above : 1 ≤ log start) (upper : log (2 * (start : ℝ)) ≤ log side)
    (room : rate ^ 4 ≤ start) (many : 100 * (start : ℝ) ≤ rate * (block start).card)
    (few : (∑ prime ∈ block start, ((slopes prime).card : ℝ)) ≤
      2 * (start : ℝ) * (block start).card / rate ^ 100) :
    ∃ table : Table (orderAt start rate), bivariate table ≠ 0 ∧
      ∀ (horizontal vertical : ℕ) (primes : Finset ℕ), horizontal ≤ side → vertical ≤ side →
        primes ⊆ block start → ((block start).card : ℝ) / rate ^ 2 ≤ primes.card →
        (∀ prime ∈ primes, ∃ slope ∈ slopes prime,
          (vertical + horizontal * slope) % prime = original prime % prime) →
        (bivariate table).evalEval (horizontal : ℤ) (vertical : ℤ) = 0 := by
  obtain ⟨count, lines, total, bounded, encode⟩ := line_family start original slopes
  obtain ⟨height, table, cost, nonzero, _, _, vanish⟩ :=
    bounded_interpolation lines (orderAt start rate)
  have number : (count : ℝ) ≤ 2 * (start : ℝ) * (block start).card / rate ^ 100 := by
    rwa [total, Nat.cast_sum]
  have positive : 1 ≤ side := Nat.one_le_cast (α := ℝ) |>.mp
    ((log_pos_iff (Nat.cast_nonneg side)).mp (by linarith only [topPos])).le
  refine ⟨table, nonzero, fun horizontal vertical primes left right inside common hit => ?_⟩
  exact vanish horizontal vertical side primes positive (by simpa using left) (by simpa using right)
    (encode horizontal vertical primes inside hit)
    (force_zero large topPos small above upper room rfl many number
      (cost.trans (line_product_bound bounded _)) inside common)

end Jacobsthal.Interpolation
