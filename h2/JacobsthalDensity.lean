-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCentered
public import JacobsthalCoreLength
public import JacobsthalRowCost

@[expose] public section

open Finset Real

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary Spectrum

theorem moderate {ell : ℝ} (large : 10 ^ 24 ≤ ell) (big : 10 ^ 9 * (300 + gap) ≤ ell)
    (costSmall : fareyFactor ≤ ell) :
    4 * fareyFactor * (exp ((200 + gap) * ell) + 1) * exp ell ≤ exp (gain ell / 20) ^ 1950 := by
  have pos : 0 < ell := by linarith
  have factor := fareyFactor_pos
  have wide : 0 ≤ gap := by linarith only [gap_large]
  have four : 4 ≤ exp ell := by linarith only [large, add_one_le_exp ell]
  have cost : fareyFactor ≤ exp ell := by linarith only [costSmall, add_one_le_exp ell]
  have extra : exp ((200 + gap) * ell) + 1 ≤ exp ((200 + gap) * ell) * exp ell := by
    have one : 1 ≤ exp ((200 + gap) * ell) := one_le_exp_iff.mpr (by positivity)
    linarith only [one, mul_le_mul_of_nonneg_left four (exp_pos ((200 + gap) * ell)).le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul four cost factor.le (exp_pos _).le) extra (by positivity) (by positivity))
    (exp_pos ell).le).trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_nat_mul, exp_le_exp]
  push_cast
  unfold gain
  linarith only [mul_le_mul_of_nonneg_right big pos.le, sq_nonneg ell, pos]

theorem Successful.density {ell : ℝ} {width start : ℕ} {chosen : Finset ℕ}
    {table : ℕ → ℕ} {group : GroupKey (depth ell)} {draw : Lists.Draw (depth ell) (samples ell)}
    (success : Successful chosen ell width start table group draw)
    (eligible : Extension ell (log width) (log start) chosen) (ready : Ready ell)
    (positive : 0 < width) (inhabited : (block start).Nonempty)
    (low : 0.36 * log width ≤ log start) (high : ell ^ 2 ≤ log start)
    (many : (start : ℝ) ≤ exp ell * (block start).card)
    (big : 10 ^ 9 * (300 + gap) ≤ ell) (costSmall : fareyFactor ≤ ell) :
    Lists.density (block start) (score chosen ell width start table group draw)
      (exp (-1.2 * gain ell)) ≤ exp (-100 * gain ell) := by
  have startPos : 0 < start := by
    obtain ⟨prime, member⟩ := inhabited
    obtain ⟨_, below, isPrime⟩ := mem_block.mp member
    have := isPrime.pos
    omega
  obtain ⟨origin, inside, labels⟩ := success.origin
  let rows := sampleRow chosen ell width start table group draw origin
  let center := fun prime => centered (range (lengthOf width origin group.1))
    (along origin group.1 prime) (Lists.Draw.average rows) prime
  have small : 1 / exp (gain ell / 20) ^ 24 = exp (-1.2 * gain ell) := by
    rw [← exp_nat_mul, one_div, ← exp_neg]
    congr 1
    push_cast
    ring
  have saving : 1 / (exp (gain ell / 20) ^ 20) ^ 100 = exp (-100 * gain ell) := by
    rw [← exp_nat_mul, ← exp_nat_mul, one_div, ← exp_neg]
    congr 1
    push_cast
    ring
  rw [← small, ← saving]
  refine Lists.sparse_lists_power (draw := draw) (entry := rows) (centered := center)
    (sieve := fareyFactor * (start : ℝ) ^ 2) (cost := fareyFactor)
    (overhead := exp ((200 + gap) * ell)) (ratio := exp ell)
    (length := lengthOf width origin group.1) (lower := (start : ℝ))
    (sample_pos (by linarith only [ready.1])) (row_consistent eligible ready.1)
    (row_bound eligible ready.1) (exp_pos _) inhabited (Nat.cast_pos.mpr startPos)
    (fun _ member => Nat.cast_le.mpr (mem_block.mp member).1.le)
    (fun _ member candidate _ => replace_average eligible ready.1 high inside labels member candidate)
    (mul_nonneg fareyFactor_pos.le (sq_nonneg _)) ?_
    fareyFactor_pos.le (exp_pos _).le le_rfl (copies_long ready.1) (copies_short ready.1 high)
    many (success.weighted_length eligible ready positive startPos origin)
    (moderate ready.1 big costSmall)
  exact affine_large_sieve (Lists.Draw.average rows) origin startPos
    (success.short eligible ready positive startPos low high origin) (success.core eligible).2

end Jacobsthal.Cartesian
