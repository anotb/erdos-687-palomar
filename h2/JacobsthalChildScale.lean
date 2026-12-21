-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFirstLaw

@[expose] public section

open Real Finset Filter

namespace Jacobsthal.Signed.Boundary

theorem eventually_children {property : ℕ → Prop} (eventual : ∀ᶠ width in atTop, property width) :
    ∀ᶠ width : ℕ in atTop, ∀ prime : Choices width, property ((width - 1) / prime.val) := by
  obtain ⟨threshold, stable⟩ := eventually_atTop.mp eventual
  filter_upwards [eventually_gt_atTop (threshold * threshold)] with width large
  intro prime
  obtain ⟨isPrime, _, below⟩ := mem_band.mp (mem_filter.mp prime.property).1
  have primePos : 0 < (prime.val : ℝ) := Nat.cast_pos.mpr isPrime.pos
  have widthPos : 0 < (width : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt large)
  have square : prime.val * prime.val < width := by
    have bound : log ((prime.val : ℝ) * prime.val) < log width := by
      rw [log_mul primePos.ne' primePos.ne']
      linarith only [below]
    exact_mod_cast (log_lt_log_iff (mul_pos primePos primePos) widthPos).mp bound
  have fits : threshold * prime.val < width := by
    rcases le_total threshold prime.val with smaller | larger
    · exact (Nat.mul_le_mul_right prime.val smaller).trans_lt square
    · exact (Nat.mul_le_mul_left threshold larger).trans_lt large
  exact stable _ ((Nat.le_div_iff_mul_le isPrime.pos).mpr (by omega))

end Jacobsthal.Signed.Boundary
