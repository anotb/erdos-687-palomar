-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFirstBand

@[expose] public section

open Real

namespace Jacobsthal.Signed.Boundary

variable {profile : Profile} {threshold constant : ℝ}

theorem Inputs.energy_one (facts : Inputs profile threshold constant) {width : ℕ}
    (high : 2 * threshold ≤ log width) (residue : ℕ → ℕ) :
    1 ≤ Node.energy profile (constant + 1) width residue := by
  have large := facts.high
  have positive : 0 < log width := by linarith
  have logBig : 1 ≤ log (log width) :=
    (le_log_iff_exp_le positive).mpr (by linarith [exp_one_lt_three])
  have fits : floorLog (log width) ≤ log width / 3 := by
    rw [floorLog, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left logBig positive.le, positive]
  have lower := facts.lower (Buchstab.Frame.root_valid width residue)
    (by simp [Buchstab.Frame.root]) (show threshold ≤ log width by linarith) fits (by linarith) true
  have decay : rate (log width) (log width / 3) ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))
  change 1 ≤ defect profile true (Buchstab.Frame.root width residue) (log width) (log width / 3) +
    (constant + 1)
  linarith only [lower, mul_le_mul_of_nonneg_left decay facts.nonneg]

theorem Inputs.first_energy_one (facts : Inputs profile threshold constant) {width : ℕ}
    (long : 8 * threshold ≤ log width) (residue : ℕ → ℕ) {prime : ℕ}
    (member : prime ∈ band (log width / 4) (log width / 2)) :
    1 ≤ Node.energy profile (constant + 1) ((width - 1) / prime)
      ((Buchstab.Frame.root width residue).step prime).residue := by
  obtain ⟨isPrime, above, below⟩ := mem_band.mp member
  have primePos : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
  have widthPos : 0 < (width : ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! short
    simp [Nat.eq_zero_of_le_zero short] at long
    linarith [facts.high]
  have square : prime * prime < width := by
    have bound : log ((prime : ℝ) * prime) < log width := by
      rw [log_mul primePos.ne' primePos.ne']
      linarith
    exact_mod_cast (log_lt_log_iff (mul_pos primePos primePos) widthPos).mp bound
  have fits : prime ≤ (width - 1) / prime := (Nat.le_div_iff_mul_le isPrime.pos).mpr (by omega)
  exact facts.energy_one ((show 2 * threshold ≤ log prime by linarith).trans
    (log_le_log primePos (Nat.cast_le.mpr fits))) _

end Jacobsthal.Signed.Boundary
