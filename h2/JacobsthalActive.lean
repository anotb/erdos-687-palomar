-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPageProfile

@[expose] public section

open Finset
open scoped Classical

namespace Jacobsthal.Page

noncomputable def active (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (value : ℕ) :=
  data.denominator.primeFactors ∪
    ((law data width residue).pool.filter fun prime => ¬ prime ∣ value)

variable {data : EndData} {width : ℕ} {residue : ℕ → ℕ} {value prime : ℕ} {part : Finset ℕ}

theorem active_prime (member : prime ∈ active data width residue value) : prime.Prime := by
  rcases mem_union.mp member with factor | listed
  · exact (Nat.mem_primeFactors.mp factor).1
  · exact (law data width residue).primality prime (mem_filter.mp listed).1

private theorem coprime_active_product {target : ℕ} (positive : 0 < data.denominator)
    (inside : part ⊆ active data width residue value)
    (avoids : ∀ prime ∈ active data width residue value, ¬ prime ∣ target) :
    Nat.Coprime target (data.denominator * ∏ prime ∈ part, prime) := by
  refine Nat.coprime_mul_iff_right.mpr ⟨?_, Nat.coprime_prod_right_iff.mpr ?_⟩
  · apply Nat.Coprime.symm
    exact Nat.coprime_of_dvd fun prime primality divides =>
      avoids prime (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨primality, divides, positive.ne'⟩))
  · intro prime member
    exact ((active_prime (inside member)).coprime_iff_not_dvd.mpr (avoids prime (inside member))).symm

theorem active_value (positive : 0 < data.denominator)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    Nat.Coprime value (data.denominator * ∏ prime ∈ part, prime) := by
  obtain ⟨nonzero, factors⟩ := (mem_filter.mp member).2
  refine coprime_active_product positive inside ?_
  intro prime listed divides
  rcases mem_union.mp listed with factor | allowed
  · obtain ⟨primality, bad, _⟩ := Nat.mem_primeFactors.mp factor
    have inPool := factors (Nat.mem_primeFactors.mpr ⟨primality, divides, nonzero⟩)
    exact ((pool_iff data width residue prime).mp inPool).2.2.1 bad
  · exact (mem_filter.mp allowed).2 divides

theorem active_signed (positive : 0 < data.denominator)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (inside : part ⊆ active data width residue value) :
    Nat.Coprime (data.signedValue (base data residue).val).natAbs
      (data.denominator * ∏ prime ∈ part, prime) := by
  refine coprime_active_product positive inside ?_
  intro prime listed divides
  have aligned : data.numerator ≡ (data.denominator : ℤ) * (base data residue).val [ZMOD prime] :=
    Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr divides)
  rcases mem_union.mp listed with factor | allowed
  · obtain ⟨primality, bad, _⟩ := Nat.mem_primeFactors.mp factor
    have zero : (data.denominator : ℤ) * (base data residue).val ≡ 0 [ZMOD prime] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr bad) _)
    have both := Nat.dvd_gcd bad (Int.natCast_dvd.mp (Int.modEq_zero_iff_dvd.mp (aligned.trans zero)))
    rw [reduced.gcd_eq_one] at both
    exact primality.not_dvd_one both
  · obtain ⟨primality, small, _, different⟩ :=
      (pool_iff data width residue prime).mp (mem_filter.mp allowed).1
    have same := Int.natCast_modEq_iff.mpr (base_hits (data := data) residue primality small)
    exact different (aligned.trans (same.mul_left (data.denominator : ℤ)))

theorem active_coprime (positive : 0 < data.denominator)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    Nat.Coprime value (data.denominator * ∏ prime ∈ part, prime) ∧
      Nat.Coprime (data.signedValue (base data residue).val).natAbs
        (data.denominator * ∏ prime ∈ part, prime) :=
  ⟨active_value positive member inside, active_signed positive reduced inside⟩

end Jacobsthal.Page
