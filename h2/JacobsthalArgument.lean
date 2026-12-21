-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Compatibility changes are recorded in the source manifest.
module

public import JacobsthalActive
public import JacobsthalTrigger

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def residueClass (modulus : ℕ) (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) :
    ZMod modulus :=
  (value : ZMod modulus)⁻¹ * (if side then 1 else -1) *
    (data.signedValue (base data residue).val : ZMod modulus)

def oriented (side : Bool) (amount : ℤ) : ℤ := if side then amount else -amount

variable {data : EndData} {width value modulus number : ℕ} {residue : ℕ → ℕ} {part : Finset ℕ}

theorem residueClass_iff (data : EndData) (residue : ℕ → ℕ) (side : Bool)
    (coprime : Nat.Coprime value modulus) :
    (number : ZMod modulus) = residueClass modulus data residue side value ↔
      (value : ℤ) * number ≡ oriented side (data.signedValue (base data residue).val)
        [ZMOD modulus] := by
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr coprime
  rw [← unit.mul_right_inj, residueClass, ← mul_assoc, ← mul_assoc,
    ZMod.mul_inv_of_unit _ unit, one_mul, ← ZMod.intCast_eq_intCast_iff]
  cases side <;> simp [oriented]

theorem residueClass_unit (data : EndData) (residue : ℕ → ℕ) (side : Bool)
    (coprime : Nat.Coprime value modulus)
    (reduced : Nat.Coprime (data.signedValue (base data residue).val).natAbs modulus) :
    IsUnit (residueClass modulus data residue side value) := by
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr coprime
  have inverse : IsUnit (value : ZMod modulus)⁻¹ :=
    IsUnit.mul_iff.mp ((ZMod.mul_inv_of_unit _ unit).symm ▸ isUnit_one :
      IsUnit ((value : ZMod modulus) * (value : ZMod modulus)⁻¹)) |>.2
  refine (inverse.mul ?_).mul ?_
  · split <;> simp
  · rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one,
      Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact reduced.symm.gcd_eq_one

def intersectionMod (data : EndData) (part : Finset ℕ) :=
  data.denominator * ∏ prime ∈ part, prime

theorem intersectionMod_pos (positive : 0 < data.denominator)
    (inside : part ⊆ active data width residue value) : 0 < intersectionMod data part :=
  Nat.mul_pos positive (Nat.pos_of_ne_zero
    (prime_set_product fun _ member => active_prime (inside member)).1)

theorem intersection_unit (side : Bool) (positive : 0 < data.denominator)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    IsUnit (residueClass (intersectionMod data part) data residue side value) :=
  residueClass_unit data residue side (active_value positive member inside)
    (active_signed positive reduced inside)

theorem reduce_class (side : Bool) (positive : 0 < data.denominator)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value)
    (divides : modulus ∣ intersectionMod data part)
    (hit : (number : ZMod (intersectionMod data part)) =
      residueClass (intersectionMod data part) data residue side value) :
    (number : ZMod modulus) = residueClass modulus data residue side value := by
  have coprime : Nat.Coprime value (intersectionMod data part) := active_value positive member inside
  exact (residueClass_iff data residue side (coprime.coprime_dvd_right divides)).mpr
    (((residueClass_iff data residue side coprime).mp hit).of_dvd (Int.natCast_dvd_natCast.mpr divides))

theorem Family.intersection_sign (family : Family) (side : Bool) (positive : 0 < data.denominator)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value)
    (divides : (family.key width).1 ∣ intersectionMod data part)
    (hit : (number : ZMod (intersectionMod data part)) =
      residueClass (intersectionMod data part) data residue side value) :
    (family.key width).2 (number : ZMod (family.key width).1) =
      if (family.profile data width residue).positiveSign side value then 1 else -1 := by
  have present := Nat.pos_of_dvd_of_pos divides (intersectionMod_pos positive inside)
  obtain ⟨first, second⟩ := active_coprime positive reduced member inside
  rw [reduce_class side positive member inside divides hit]
  exact (family.sign_value data width residue side value present
    (residueClass_unit data residue side (first.coprime_dvd_right divides)
      (second.coprime_dvd_right divides))).symm

end Jacobsthal.Page
