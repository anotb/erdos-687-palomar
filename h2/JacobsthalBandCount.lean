-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Adjusted Mathlib imports.
module

public import JacobsthalDyadic
public import H2Compat.WeakPNT

@[expose] public section

open Finset Real Filter

namespace Jacobsthal.Signed.Boundary

theorem block_many : ∀ᶠ start : ℕ in atTop,
    (start : ℝ) ≤ 2 * log (2 * (start : ℝ)) * (block start).card := by
  have asymptotic : Tendsto (fun value : ℕ => Chebyshev.theta value / value) atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  have doubled : Tendsto (fun value : ℕ => 2 * value) atTop atTop :=
    tendsto_atTop_mono (fun value => Nat.le_mul_of_pos_left value (by decide : 0 < 2)) tendsto_id
  filter_upwards [eventually_ge_atTop 1,
    asymptotic.eventually_le_const (by norm_num : (1 : ℝ) < 5 / 4),
    doubled.eventually (asymptotic.eventually (le_mem_nhds (by norm_num : (7 : ℝ) / 8 < 1)))]
    with start pos low high
  have first := (div_le_iff₀ (Nat.cast_pos.mpr pos : 0 < (start : ℝ))).mp low
  have second := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < 2) pos) :
    0 < ((2 * start : ℕ) : ℝ))).mp high
  have too : start ≤ 2 * start := by omega
  have nested := Nat.primesLE_mono too
  have identity : Nat.primesLE (2 * start) \ Nat.primesLE start = block start := by
    ext prime
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, mem_block]
    grind
  have upper : Chebyshev.theta (2 * start : ℕ) - Chebyshev.theta start ≤
      (block start).card * log (2 * (start : ℝ)) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
      ← sum_sdiff_eq_sub nested, identity, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun prime member => ?_
    obtain ⟨_, below, isPrime⟩ := mem_block.mp member
    exact log_le_log (Nat.cast_pos.mpr isPrime.pos) (by exact_mod_cast below)
  push_cast at second upper
  linarith only [upper, first, second]

end Jacobsthal.Signed.Boundary
