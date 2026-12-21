-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCongruence
public import JacobsthalBonferroni

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

def unsieved (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) : Finset ℕ :=
  (range width).filter fun point => decide (0 < data.signedValue point) = side ∧
    ∃ tail, data.splitAt width point value tail

def primeSet (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ)
    (part : Finset ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊data.plateRight width side value⌋₊).filter fun tail =>
    exp (90 / 100 * log width) < (tail : ℝ) ∧ inPlate data width side value tail ∧
      (tail : ZMod (intersectionMod data part)) =
        residueClass (intersectionMod data part) data residue side value

variable {data : EndData} {width point value tail : ℕ} {residue : ℕ → ℕ}
    {side : Bool} {part : Finset ℕ}

theorem mem_primeSet : tail ∈ primeSet data width residue side value part ↔
    tail.Prime ∧ exp (90 / 100 * log width) < (tail : ℝ) ∧ inPlate data width side value tail ∧
      (tail : ZMod (intersectionMod data part)) =
        residueClass (intersectionMod data part) data residue side value := by
  rw [primeSet, mem_filter, Nat.mem_primesLE]
  refine ⟨fun facts => ⟨facts.1.2, facts.2⟩, fun facts => ⟨⟨?_, facts.1⟩, facts.2⟩⟩
  apply Nat.le_floor
  have bounds := facts.2.2.1
  unfold inPlate at bounds
  split at bounds
  · exact bounds.2.le
  · exact bounds.2

theorem block_eq (side : Bool) (params : data.LayerParams width residue (law data width residue))
    (low : data.low ≤ data.large) (member : value ∈ (law data width residue).samples) :
    data.block width residue side value =
      (unsieved data width side value).filter fun point =>
        ∀ prime ∈ active data width residue value, point % prime ≠ residue prime % prime := by
  ext point
  simp only [EndData.block, unsieved, mem_filter]
  constructor
  · rintro ⟨bound, avoids, sign, tail, valid⟩
    exact ⟨⟨bound, sign, tail, valid⟩, (avoidance_iff params low member valid).mp avoids⟩
  · rintro ⟨⟨bound, sign, tail, valid⟩, avoids⟩
    exact ⟨bound, (avoidance_iff params low member valid).mpr avoids, sign, tail, valid⟩

theorem split_of_sample (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples) (prime : tail.Prime)
    (high : exp (90 / 100 * log width) < (tail : ℝ))
    (identity : data.signedValue point = oriented side ((value : ℤ) * tail)) :
    data.splitAt width point value tail := by
  obtain ⟨bound, nonzero, factors⟩ := mem_filter.mp member
  refine ⟨((signed_split member prime).mpr identity).1, ?_, ?_, prime, high⟩
  · have small := Nat.le_of_lt_succ (mem_range.mp bound)
    rw [params.cutoff] at small
    exact (Nat.le_floor_iff (exp_pos _).le).mp small
  · intro factor primality divides
    exact ((params.pool factor).mp (factors (primality.mem_primeFactors divides nonzero))).2.1

def tailAt (data : EndData) (value point : ℕ) := (data.signedValue point).natAbs / value

theorem tailAt_eq (positive : 0 < value) (valid : data.splitAt width point value tail) :
    tailAt data value point = tail := by
  rw [tailAt, valid.1, Nat.mul_div_cancel_left _ positive]

theorem unsieved_identity (member : value ∈ (law data width residue).samples)
    (original : point ∈ unsieved data width side value) :
    data.signedValue point = oriented side ((value : ℤ) * tailAt data value point) := by
  obtain ⟨_, sign, tail, valid⟩ := mem_filter.mp original
  rw [tailAt_eq (Nat.pos_of_ne_zero (mem_filter.mp member).2.1) valid]
  exact (signed_split member valid.2.2.2.1).mp ⟨valid.1, sign⟩

theorem intersection_card (side : Bool)
    (params : data.LayerParams width residue (law data width residue))
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value) :
    ((unsieved data width side value).filter fun point =>
      ∀ prime ∈ part, point % prime = residue prime % prime).card =
      (primeSet data width residue side value part).card := by
  have positive := params.geometry.denominator_pos
  have valPos := Nat.pos_of_ne_zero (mem_filter.mp member).2.1
  refine card_bij (fun point _ => tailAt data value point) ?_ ?_ ?_
  · intro point present
    obtain ⟨original, hits⟩ := mem_filter.mp present
    obtain ⟨bound, sign, tail, valid⟩ := mem_filter.mp original
    have identity := (signed_split member valid.2.2.2.1).mp ⟨valid.1, sign⟩
    rw [tailAt_eq valPos valid, mem_primeSet]
    exact ⟨valid.2.2.2.1, valid.2.2.2.2, ((point_iff (residue := residue) positive valPos).mpr
      ⟨point, mem_range.mp bound, identity⟩).1, (hit_iff params member inside identity).mp hits⟩
  · intro left first right second equal
    apply signed_injective positive
    change tailAt data value left = tailAt data value right at equal
    rw [unsieved_identity member (mem_filter.mp first).1, equal,
      ← unsieved_identity member (mem_filter.mp second).1]
  · intro tail present
    obtain ⟨prime, high, plate, classEq⟩ := mem_primeSet.mp present
    have congruent := (residueClass_iff data residue side
      (active_value positive member inside)).mp classEq
    have baseEq := congruent.of_dvd (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_mul_right data.denominator (∏ prime ∈ part, prime)))
    obtain ⟨point, bound, identity⟩ := (point_iff positive valPos).mp ⟨plate, baseEq⟩
    have valid := split_of_sample params member prime high identity
    exact ⟨point, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr bound,
      ((signed_split member prime).mpr identity).2, tail, valid⟩,
      (hit_iff params member inside identity).mpr classEq⟩, tailAt_eq valPos valid⟩

theorem block_truncation (side : Bool)
    (params : data.LayerParams width residue (law data width residue))
    (low : data.low ≤ data.large) (member : value ∈ (law data width residue).samples)
    {order : ℕ} (positive : 1 ≤ order) :
    |(∑ part ∈ (active data width residue value).powerset with part.card < order,
        (-1 : ℝ) ^ part.card * (primeSet data width residue side value part).card) -
      ((data.block width residue side value).card : ℝ)| ≤
      ∑ part ∈ (active data width residue value).powersetCard order,
        ((primeSet data width residue side value part).card : ℝ) := by
  let hits (prime point : ℕ) := point % prime = residue prime % prime
  have bound := Bonferroni.truncation (active data width residue value)
    (unsieved data width side value) hits positive
  rw [block_eq side params low member]
  refine le_trans ?_ (le_trans bound ?_)
  · apply le_of_eq
    congr 2
    · refine sum_congr rfl fun part present => ?_
      rw [← intersection_card side params member (mem_powerset.mp (mem_filter.mp present).1)]
      congr 3
      ext point
      simp only [mem_filter, hits]
    · congr 2
      ext point
      simp only [mem_filter, hits, ne_eq]
  · refine le_of_eq (sum_congr rfl fun part present => ?_)
    rw [← intersection_card side params member (mem_powersetCard.mp present).1]
    congr 2
    ext point
    simp only [mem_filter, hits]

end Jacobsthal.Page
