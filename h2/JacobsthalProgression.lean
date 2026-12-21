-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalRecord

@[expose] public section

open Finset

namespace Jacobsthal.Cartesian

def lengthOf (width origin step : ℕ) := Buchstab.childWidth width (fun _ => origin) step

theorem progression_sum {width origin step : ℕ} (inside : origin < step) (test : ℕ → ℝ)
    (supported : ∀ point : ℕ, test point ≠ 0 → point % step = origin) :
    (∑ point ∈ range width, test point) =
      ∑ index ∈ range (lengthOf width origin step), test (origin + step * index) := by
  have positive := (Nat.zero_le origin).trans_lt inside
  have fits (index : ℕ) : index < lengthOf width origin step ↔ origin + step * index < width := by
    simpa only [lengthOf, Buchstab.liftPoint, Nat.mod_eq_of_lt inside] using
      Buchstab.child_fits width (fun _ => origin) step positive index
  let selected := (range width).filter fun point => point % step = origin
  have recover (point : ℕ) (member : point ∈ selected) : origin + step * (point / step) = point := by
    rw [← (mem_filter.mp member).2, Nat.mod_add_div]
  calc
    _ = ∑ point ∈ selected, test point := by
      symm
      refine sum_subset (filter_subset _ _) fun point present missing => ?_
      by_contra nonzero
      exact missing (mem_filter.mpr ⟨present, supported point nonzero⟩)
    _ = _ := by
      symm
      refine sum_nbij' (fun index => origin + step * index) (fun point => point / step)
        ?_ ?_ ?_ recover (fun _ _ => rfl)
      · intro index member
        exact mem_filter.mpr ⟨mem_range.mpr ((fits index).mp (mem_range.mp member)),
          (Nat.add_mul_mod_self_left origin step index).trans (Nat.mod_eq_of_lt inside)⟩
      · intro point member
        apply mem_range.mpr
        rw [fits, recover point member]
        exact mem_range.mp (mem_filter.mp member).1
      · intro index _
        simpa only [Buchstab.liftPoint, Nat.mod_eq_of_lt inside] using
          Buchstab.lift_inverse (fun _ => origin) step positive index

theorem length_bound (width origin step : ℕ) :
    (lengthOf width origin step : ℝ) ≤ (width : ℝ) / step + 1 := by
  have bound : lengthOf width origin step ≤ width / step + 1 := by
    unfold lengthOf Buchstab.childWidth
    split <;> omega
  refine (Nat.cast_le (α := ℝ) |>.mpr bound).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add Nat.cast_div_le le_rfl

theorem hit_core {part : Finset ℕ} {table : ℕ → ℕ} {origin step point : ℕ}
    (inside : origin < step) (free : Squarefree step)
    (labels : ∀ prime ∈ step.primeFactors, origin % prime = table prime % prime)
    (subset : step.primeFactors ⊆ part) (hit : Square.hit table point part ≠ 0) :
    point % step = origin := by
  have agrees : ∀ prime ∈ part, point % prime = table prime % prime := by
    by_contra missed
    exact hit (by rw [Square.hit, ite_eq_right missed])
  have coprime : ∀ first ∈ step.primeFactors, ∀ second ∈ step.primeFactors,
      first ≠ second → first.Coprime second :=
    fun _ left _ right => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors left)
      (Nat.prime_of_mem_primeFactors right)).mpr
  have pairwise : step.primeFactors.toList.Pairwise Nat.Coprime :=
    step.primeFactors.nodup_toList.pairwise_of_forall_ne (by simpa only [mem_toList] using coprime)
  have combined := Nat.modEq_list_map_prod_iff (a := point) (b := origin) (s := id) pairwise
  rw [prod_map_toList] at combined
  simp only [mem_toList, id_eq] at combined
  rw [Nat.prod_primeFactors_of_squarefree free] at combined
  have same : point ≡ origin [MOD step] := combined.mpr fun prime member =>
    (agrees prime (subset member)).trans (labels prime member).symm
  exact (show point % step = origin % step from same).trans (Nat.mod_eq_of_lt inside)

end Jacobsthal.Cartesian
