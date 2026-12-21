-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSieve

@[expose] public section

open Finset Real

namespace Jacobsthal.Denominator

noncomputable def shellMass (lower upper divisor : ℕ) : ℝ :=
  ∑ value ∈ (Ioc lower upper).filter (fun value => divisor ∣ value), (value : ℝ)⁻¹

private theorem shell_quotients {lower upper divisor : ℕ} (pos : 0 < divisor) :
    shellMass lower upper divisor =
      (∑ quotient ∈ Ioc (lower / divisor) (upper / divisor), (quotient : ℝ)⁻¹) / divisor := by
  rw [shellMass, sum_div]
  symm
  refine sum_nbij' (fun quotient => quotient * divisor) (fun value => value / divisor)
    ?_ ?_ ?_ ?_ ?_
  · intro quotient member
    obtain ⟨above, below⟩ := mem_Ioc.mp member
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pos).mp above,
      (Nat.le_div_iff_mul_le pos).mp below⟩, dvd_mul_left _ _⟩
  · intro value member
    obtain ⟨inside, divides⟩ := mem_filter.mp member
    obtain ⟨above, below⟩ := mem_Ioc.mp inside
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul pos, Nat.le_div_iff_mul_le pos, Nat.div_mul_cancel divides]
    exact ⟨above, below⟩
  · exact fun quotient _ => Nat.mul_div_cancel quotient pos
  · exact fun _ member => Nat.div_mul_cancel (mem_filter.mp member).2
  · intro quotient _
    rw [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, mul_comm]

private theorem harmonic_interval {lower upper : ℕ} (order : lower ≤ upper) :
    (∑ value ∈ Ioc lower upper, (value : ℝ)⁻¹) = (harmonic upper : ℝ) - harmonic lower := by
  have split : Icc 1 lower ∪ Ioc lower upper = Icc 1 upper := by
    ext value
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have separate : Disjoint (Icc 1 lower) (Ioc lower upper) :=
    disjoint_left.mpr fun _ left right => (mem_Ioc.mp right).1.not_ge (mem_Icc.mp left).2
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← split, sum_union separate, add_sub_cancel_left]

theorem shell_error {lower upper divisor : ℕ} (pos : 0 < divisor) (fits : divisor ≤ lower)
    (order : lower ≤ upper) :
    |shellMass lower upper divisor - (log upper - log lower) / divisor| ≤ 4 / (divisor : ℝ) := by
  have divisorPos : 0 < (divisor : ℝ) := Nat.cast_pos.mpr pos
  have endpoint (value : ℕ) (inside : divisor ≤ value) :
      log value - log divisor ≤ (harmonic (value / divisor) : ℝ) ∧
      (harmonic (value / divisor) : ℝ) ≤ 1 + (log value - log divisor) := by
    have valuePos : 0 < (value : ℝ) := Nat.cast_pos.mpr (pos.trans_le inside)
    have ratio : 1 ≤ (value : ℝ) / divisor := (one_le_div divisorPos).mpr (Nat.cast_le.mpr inside)
    have low := log_le_harmonic_floor _ (zero_le_one.trans ratio)
    have high := harmonic_floor_le_one_add_log _ ratio
    rw [Nat.floor_div_eq_div, log_div valuePos.ne' divisorPos.ne'] at low high
    exact ⟨low, high⟩
  obtain ⟨lowLeft, highLeft⟩ := endpoint lower fits
  obtain ⟨lowRight, highRight⟩ := endpoint upper (fits.trans order)
  rw [shell_quotients pos, harmonic_interval (Nat.div_le_div_right order), ← sub_div,
    abs_div, abs_of_pos divisorPos]
  apply div_le_div_of_nonneg_right _ divisorPos.le
  exact abs_le.mpr ⟨by linarith only [lowRight, highLeft], by linarith only [lowLeft, highRight]⟩

end Jacobsthal.Denominator
