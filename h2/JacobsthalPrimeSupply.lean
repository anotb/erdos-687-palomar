-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalMertens
public import JacobsthalDivisorMoment

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace Jacobsthal.Denominator

noncomputable def supply (ell : ℝ) :=
  Mertens.through (exp (0.008 * ell)) \ Mertens.through (ell ^ 2)

theorem supply_mem {ell : ℝ} {prime : ℕ} (member : prime ∈ supply ell) :
    prime.Prime ∧ ell ^ 2 < log prime ∧ log prime ≤ exp (0.008 * ell) := by
  obtain ⟨inside, outside⟩ := mem_sdiff.mp member
  obtain ⟨isPrime, below⟩ := Mertens.through_mem.mp inside
  exact ⟨isPrime, lt_of_not_ge fun early ↦ outside (Mertens.through_mem.mpr ⟨isPrime, early⟩), below⟩

theorem supply_large : ∀ᶠ ell : ℝ in atTop, 1000 ≤ load (supply ell) ∧
    (⌊ell / 400⌋₊ : ℝ) ≤ load (supply ell) / 2 := by
  have slow : Tendsto (fun ell : ℝ ↦ log ell / ell) atTop (𝓝 0) := by
    simpa using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (200000 : ℝ), eventually_ge_atTop (2000 * Mertens.constant),
    slow.eventually_le_const (show (0 : ℝ) < 0.001 by norm_num)] with ell large enough tiny
  have pos : 0 < ell := by linarith
  have square : 1 ≤ ell ^ 2 := one_le_pow₀ (by linarith)
  have logSmall : log (ell ^ 2) ≤ 0.002 * ell := by
    rw [log_pow, Nat.cast_ofNat]
    linarith only [(div_le_iff₀ pos).mp tiny]
  have ordered : ell ^ 2 ≤ exp (0.008 * ell) :=
    (log_le_iff_le_exp (by positivity)).mp (by linarith)
  have nested : Mertens.through (ell ^ 2) ⊆ Mertens.through (exp (0.008 * ell)) := by
    intro prime present
    obtain ⟨isPrime, below⟩ := Mertens.through_mem.mp present
    exact Mertens.through_mem.mpr ⟨isPrime, below.trans ordered⟩
  have low := (abs_le.mp (Mertens.cumulative square)).2
  have high := (abs_le.mp (Mertens.cumulative (square.trans ordered))).1
  rw [← sum_sdiff nested, log_exp] at high
  simp only [one_div] at low high
  have bound : ell / 200 ≤ load (supply ell) := by
    rw [load, supply]
    linarith only [low, high, enough, logSmall, div_le_self Mertens.constant_nonneg square,
      div_le_self Mertens.constant_nonneg (square.trans ordered)]
  have floorBound := Nat.floor_le (show 0 ≤ ell / 400 by positivity)
  exact ⟨by linarith only [large, bound], by linarith only [floorBound, bound]⟩

end Jacobsthal.Denominator
