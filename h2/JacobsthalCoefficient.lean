-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalActiveDensity
public import JacobsthalArgument

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

variable (family : Family) {data : EndData} {width value : ℕ} {residue : ℕ → ℕ}

def Family.symbol (width modulus number : ℕ) : ℝ :=
  if (family.key width).1 ∣ modulus then
    ((family.key width).2 (number : ZMod (family.key width).1)).re
  else 0

def representative (data : EndData) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) (part : Finset ℕ) :=
  (residueClass (intersectionMod data part) data residue side value).val

theorem representative_hit (side : Bool) (positive : 0 < data.denominator) {part : Finset ℕ}
    (inside : part ⊆ active data width residue value) :
    (representative data residue side value part : ZMod (intersectionMod data part)) =
      residueClass (intersectionMod data part) data residue side value := by
  let instancePos : NeZero (intersectionMod data part) := ⟨(intersectionMod_pos positive inside).ne'⟩
  exact ZMod.natCast_zmod_val _

theorem Family.symbol_eq (side : Bool) (positive : 0 < data.denominator)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (member : value ∈ (law data width residue).samples)
    {part : Finset ℕ} (inside : part ⊆ active data width residue value) :
    family.symbol width (intersectionMod data part) (representative data residue side value part) =
      if (family.key width).1 ∣ intersectionMod data part then
        (if (family.profile data width residue).positiveSign side value then 1 else -1)
      else 0 := by
  unfold Family.symbol
  split
  · rename_i divides
    rw [family.intersection_sign side positive reduced member inside divides
      (representative_hit side positive inside)]
    split <;> simp
  · rfl

theorem Family.density_support (width : ℕ) (residue : ℕ → ℕ) (value : ℕ)
    (positive : 0 < data.denominator) (prime : ℕ) (primality : prime.Prime)
    (outside : prime ∉ active data width residue value) :
    (family.profile data width residue).density value prime = 0 := by
  have misses : ¬ prime ∣ data.denominator := fun divides =>
    outside (mem_union_left _ (primality.mem_primeFactors divides positive.ne'))
  have other : ¬ (prime ∈ (law data width residue).pool ∧ ¬ prime ∣ value) :=
    fun both => outside (mem_union_right _ (mem_filter.mpr both))
  unfold Character.Profile.density
  exact (ite_eq_right misses).trans (ite_eq_right other)

def volume (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (value : ℕ) : ℝ :=
  (data.denominator.totient : ℝ) / data.denominator * ((law data width residue).mass value * value)

def localWeight (data : EndData) (part : Finset ℕ) : ℝ :=
  (data.denominator.totient : ℝ) / (Nat.totient (intersectionMod data part) : ℝ)

theorem ordinary_sum (family : Family) (positive : 0 < data.denominator)
    (member : value ∈ (law data width residue).samples) :
    (∑ part ∈ (active data width residue value).powerset,
      (-1 : ℝ) ^ part.card * localWeight data part) = volume data width residue value := by
  unfold volume
  rw [← family.active_product positive member]
  simp only [sub_eq_add_neg, prod_one_add, prod_neg]
  refine sum_congr rfl fun part present => ?_
  rw [family.intersection_density positive (mem_powerset.mp present)]
  rfl

theorem Family.character_sum (side : Bool) (positive : 0 < data.denominator)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (member : value ∈ (law data width residue).samples) (nonzero : (law data width residue).mass value ≠ 0) :
    (∑ part ∈ (active data width residue value).powerset, (-1 : ℝ) ^ part.card *
      localWeight data part * family.symbol width (intersectionMod data part)
        (representative data residue side value part)) =
      volume data width residue value * (family.profile data width residue).coefficient side value := by
  have regular := family.active_regular_of_mass positive member nonzero
  have identity := (family.profile data width residue).correction_eq side value positive
    (fun _ listed => active_prime listed) regular (family.density_support width residue value positive)
  have product := (div_eq_iff (prod_ne_zero_iff.mpr regular)).mp identity
  rw [family.active_product positive member] at product
  unfold volume
  rw [mul_comm _ (Character.Profile.coefficient _ _ _), ← product,
    Character.Profile.correction, sum_filter, mul_sum]
  refine sum_congr rfl fun part present => ?_
  have inside := mem_powerset.mp present
  rw [family.symbol_eq side positive reduced member inside, family.intersection_density positive inside]
  change _ * (if (family.key width).1 ∣ intersectionMod data part then _ else 0) =
    _ * (if (family.key width).1 ∣ intersectionMod data part then
      (-1 : ℝ) ^ part.card * localWeight data part else 0)
  split <;> ring

end Jacobsthal.Page
