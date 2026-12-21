-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalActive

@[expose] public section

open Finset Real

namespace Jacobsthal.Page

variable {data : EndData} {width : ℕ} {residue : ℕ → ℕ} {value prime point tail : ℕ}

theorem active_small (params : data.LayerParams width residue (law data width residue))
    (listed : prime ∈ active data width residue value) : prime ≤ data.low := by
  rcases mem_union.mp listed with factor | allowed
  · exact (Nat.le_of_mem_primeFactors factor).trans params.geometry.denominator_low
  · exact ((params.pool prime).mp (mem_filter.mp allowed).1).2.1

theorem avoidance_iff (params : data.LayerParams width residue (law data width residue))
    (low : data.low ≤ data.large) (member : value ∈ (law data width residue).samples)
    (split : data.splitAt width point value tail) :
    (∀ prime : ℕ, prime.Prime → prime ≤ data.low → point % prime ≠ residue prime % prime) ↔
      (∀ prime ∈ active data width residue value, point % prime ≠ residue prime % prime) := by
  constructor
  · exact fun sifted prime listed => sifted prime (active_prime listed) (active_small params listed)
  intro avoids prime primality small hit
  refine avoids prime ?_ hit
  by_cases factor : prime ∣ data.denominator
  · exact mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨primality, factor, params.geometry.denominator_pos.ne'⟩)
  have congruent : point ≡ residue prime [MOD prime] := hit
  have same := (Int.natCast_modEq_iff.mpr congruent).mul_left (data.denominator : ℤ)
  have absent : ¬ prime ∣ value := by
    intro divides
    obtain ⟨nonzero, factors⟩ := (mem_filter.mp member).2
    have listed := factors (Nat.mem_primeFactors.mpr ⟨primality, divides, nonzero⟩)
    have signed : prime ∣ (data.signedValue point).natAbs := by
      rw [split.1]
      exact dvd_mul_of_dvd_left divides _
    have aligned : data.numerator ≡ (data.denominator : ℤ) * point [ZMOD prime] :=
      Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr signed)
    exact ((params.pool prime).mp listed).2.2.2 (aligned.trans same)
  refine mem_union_right _ (mem_filter.mpr
    ⟨(params.pool prime).mpr ⟨primality, small, factor, ?_⟩, absent⟩)
  intro aligned
  have signed : prime ∣ (data.signedValue point).natAbs :=
    Int.natCast_dvd.mp (aligned.trans same.symm).dvd
  rw [split.1] at signed
  have divides := (primality.dvd_mul.mp signed).resolve_left absent
  have equal := (Nat.prime_dvd_prime_iff_eq primality split.2.2.2.1).mp divides
  have above : data.large < tail := by
    refine (Nat.cast_lt (α := ℝ)).mp (lt_of_le_of_lt (params.geometry.upper.trans ?_) split.2.2.2.2)
    exact exp_le_exp.mpr (by linarith only [log_nonneg params.large])
  exact ((small.trans low).trans_lt above).ne equal

end Jacobsthal.Page
