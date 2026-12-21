-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalFiberCount
public import JacobsthalIntersection

@[expose] public section

open Finset

namespace Jacobsthal.Square

noncomputable def hit (table : ℕ → ℕ) (point : ℕ) (part : Finset ℕ) : ℝ :=
  if ∀ prime ∈ part, point % prime = table prime % prime then 1 else 0

noncomputable def reference (part : Finset ℕ) : ℝ :=
  (∏ prime ∈ part, (prime : ℝ))⁻¹

noncomputable def err (width : ℕ) (table : ℕ → ℕ) (prime : ℕ) (part : Finset ℕ) : ℝ :=
  (∑ point ∈ fiber width table prime, hit table point part) -
    ((width : ℝ) / prime) * reference part

theorem hit_union (table : ℕ → ℕ) (point : ℕ) (left right : Finset ℕ) :
    hit table point (left ∪ right) = hit table point left * hit table point right := by
  unfold hit
  by_cases both : ∀ prime ∈ left ∪ right, point % prime = table prime % prime
  · obtain ⟨first, second⟩ := Finset.forall_mem_union.mp both
    rw [ite_eq_left both, ite_eq_left first, ite_eq_left second, one_mul]
  rw [ite_eq_right both]
  by_cases first : ∀ prime ∈ left, point % prime = table prime % prime
  · have second : ¬ ∀ prime ∈ right, point % prime = table prime % prime :=
      fun allRight => both (Finset.forall_mem_union.mpr ⟨first, allRight⟩)
    rw [ite_eq_right second, mul_zero]
  rw [ite_eq_right first, zero_mul]

theorem err_bound {width prime : ℕ} {table : ℕ → ℕ} {part : Finset ℕ}
    (isPrime : prime.Prime) (fresh : prime ∉ part) (valid : ∀ other ∈ part, Nat.Prime other) :
    |err width table prime part| ≤ 1 := by
  have joined : (fiber width table prime).filter
      (fun point => ∀ other ∈ part, point % other = table other % other) =
      (range width).filter
        (fun point => ∀ other ∈ insert prime part, point % other = table other % other) := by
    ext point
    simp only [fiber, mem_filter, Finset.forall_mem_insert, and_assoc]
  have estimate := Signed.intersection_bound (insert prime part) table width
    ((Finset.forall_mem_insert prime part Nat.Prime).mpr ⟨isPrime, valid⟩)
  rw [prod_insert fresh, div_mul_eq_div_div] at estimate
  unfold err hit reference
  rw [sum_boole, joined, ← div_eq_mul_inv]
  exact estimate

end Jacobsthal.Square
