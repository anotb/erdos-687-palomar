-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalActive

@[expose] public section

open Finset Real
open scoped Classical

namespace Jacobsthal.Page

variable {source : Character.Law} {value : ℕ}

theorem zero_mass (member : value ∈ source.samples) (zero : source.mass value = 0) :
    2 ∈ source.pool ∧ ¬ 2 ∣ value := by
  have nonzero : (value : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_filter.mp member).2.1
  rw [Character.Law.mass_eq member, div_eq_iff nonzero, zero_mul] at zero
  obtain ⟨prime, listed, vanishes⟩ := prod_eq_zero_iff.mp zero
  obtain ⟨belongs, missing⟩ := mem_filter.mp listed
  have high : (2 : ℝ) ≤ prime := by exact_mod_cast (source.primality prime belongs).two_le
  have valid : (prime : ℝ) - 1 ≠ 0 := by linarith only [high]
  have relation := (eq_div_iff valid).mp (sub_eq_zero.mp vanishes)
  have equal : prime = 2 := by
    exact_mod_cast (show (prime : ℝ) = 2 by linarith only [relation])
  subst prime
  exact ⟨belongs, missing⟩

private theorem same_parity {first second other : ℤ}
    (left : ¬ first ≡ other [ZMOD 2]) (right : ¬ second ≡ other [ZMOD 2]) :
    first ≡ second [ZMOD 2] := by
  unfold Int.ModEq at *
  omega

theorem zero_mass_block {data : EndData} {width : ℕ} {residue : ℕ → ℕ}
    (params : data.LayerParams width residue source) (member : value ∈ source.samples)
    (zero : source.mass value = 0) (side : Bool) :
    data.block width residue side value = ∅ := by
  obtain ⟨two, odd⟩ := zero_mass member zero
  obtain ⟨primality, small, free, different⟩ := (params.pool 2).mp two
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro point present
  obtain ⟨_, sifted, _, tail, split⟩ := mem_filter.mp present
  have distinct : ¬ (data.denominator : ℤ) * point ≡
      (data.denominator : ℤ) * residue 2 [ZMOD (2 : ℕ)] := by
    intro same
    rw [← Int.natCast_mul, ← Int.natCast_mul] at same
    exact sifted 2 primality small (Nat.ModEq.cancel_left_of_coprime
      (primality.coprime_iff_not_dvd.mpr free) (Int.natCast_modEq_iff.mp same))
  have divides : 2 ∣ (data.signedValue point).natAbs :=
    Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (same_parity different distinct))
  rw [split.1] at divides
  have evenTail := (primality.dvd_mul.mp divides).resolve_left odd
  have equal := (Nat.prime_dvd_prime_iff_eq primality split.2.2.2.1).mp evenTail
  have above : (2 : ℝ) < (tail : ℝ) := by
    refine lt_trans ?_ split.2.2.2.2
    linarith only [params.high, add_one_le_exp (90 / 100 * log width)]
  exact (show 2 < tail by exact_mod_cast above).ne equal

end Jacobsthal.Page
