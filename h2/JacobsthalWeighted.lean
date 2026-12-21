-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBlockCount

@[expose] public section

open Finset
open scoped Classical

namespace Jacobsthal.Bonferroni

theorem weighted (primes points : Finset ℕ) (hits : ℕ → ℕ → Prop) (weight : ℕ → ℝ)
    (nonneg : ∀ point ∈ points, 0 ≤ weight point) {order : ℕ} (positive : 1 ≤ order) :
    |(∑ part ∈ primes.powerset with part.card < order, (-1 : ℝ) ^ part.card *
      ∑ point ∈ points with ∀ prime ∈ part, hits prime point, weight point) -
      (∑ point ∈ points with ∀ prime ∈ primes, ¬hits prime point, weight point)| ≤
    ∑ part ∈ primes.powersetCard order,
      ∑ point ∈ points with ∀ prime ∈ part, hits prime point, weight point := by
  simp only [sum_filter (s := points), mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun point present => ?_)
  have single := truncation primes {point} hits positive
  simp only [← sum_boole, sum_singleton] at single
  have scaled := mul_le_mul_of_nonneg_right single (nonneg point present)
  rw [← abs_of_nonneg (nonneg point present)] at scaled
  rw [← abs_mul, abs_of_nonneg (nonneg point present)] at scaled
  simpa only [sub_mul, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul] using scaled

end Jacobsthal.Bonferroni

namespace Jacobsthal.Page

variable {data : EndData} {width value : ℕ} {residue : ℕ → ℕ} {side : Bool} {part : Finset ℕ}

theorem tail_injective (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples) (side : Bool) :
    Set.InjOn (tailAt data value) (unsieved data width side value) := by
  intro left first right second equal
  apply signed_injective params.geometry.denominator_pos
  rw [unsieved_identity member first, equal, ← unsieved_identity member second]

theorem weighted_intersection (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples) (side : Bool)
    (inside : part ⊆ active data width residue value) (weight : ℕ → ℝ) :
    (∑ point ∈ unsieved data width side value with ∀ prime ∈ part,
      point % prime = residue prime % prime, weight (tailAt data value point)) =
      ∑ tail ∈ primeSet data width residue side value part, weight tail := by
  let points := (unsieved data width side value).filter fun point =>
    ∀ prime ∈ part, point % prime = residue prime % prime
  have injective : Set.InjOn (tailAt data value) points :=
    (tail_injective params member side).mono (by exact_mod_cast (filter_subset _ _))
  have subset : points.image (tailAt data value) ⊆ primeSet data width residue side value part := by
    intro number present
    obtain ⟨point, listed, rfl⟩ := mem_image.mp present
    obtain ⟨original, hits⟩ := mem_filter.mp listed
    obtain ⟨bound, sign, tail, valid⟩ := mem_filter.mp original
    have identity := (signed_split member valid.2.2.2.1).mp ⟨valid.1, sign⟩
    have valPos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
    rw [tailAt_eq valPos valid, mem_primeSet]
    exact ⟨valid.2.2.2.1, valid.2.2.2.2, ((point_iff (residue := residue)
      params.geometry.denominator_pos valPos).mpr ⟨point, mem_range.mp bound, identity⟩).1,
      (hit_iff params member inside identity).mp hits⟩
  have equality := eq_of_subset_of_card_le subset (by
    rw [card_image_of_injOn injective, ← intersection_card side params member inside])
  rw [← equality, sum_image injective]

theorem weighted_block (side : Bool)
    (params : data.LayerParams width residue (law data width residue))
    (low : data.low ≤ data.large) (member : value ∈ (law data width residue).samples)
    (weight : ℕ → ℝ) (nonnegative : ∀ tail, 0 ≤ weight tail)
    {order : ℕ} (positive : 1 ≤ order) :
    |(∑ part ∈ (active data width residue value).powerset with part.card < order,
        (-1 : ℝ) ^ part.card * ∑ tail ∈ primeSet data width residue side value part, weight tail) -
      (∑ point ∈ data.block width residue side value, weight (tailAt data value point))| ≤
      ∑ part ∈ (active data width residue value).powersetCard order,
        ∑ tail ∈ primeSet data width residue side value part, weight tail := by
  let hits (prime point : ℕ) := point % prime = residue prime % prime
  have bound := Bonferroni.weighted (active data width residue value)
    (unsieved data width side value) hits (fun point => weight (tailAt data value point))
    (fun _ _ => nonnegative _) positive
  rw [block_eq side params low member]
  refine le_trans ?_ (le_trans bound ?_)
  · apply le_of_eq
    congr 2
    · refine sum_congr rfl fun part present => ?_
      rw [← weighted_intersection params member side (mem_powerset.mp (mem_filter.mp present).1)]
      simp only [sum_filter, hits]
    · simp only [sum_filter, hits, ne_eq]
  · refine le_of_eq (sum_congr rfl fun part present => ?_)
    rw [← weighted_intersection params member side (mem_powersetCard.mp present).1]
    simp only [sum_filter, hits]

end Jacobsthal.Page
