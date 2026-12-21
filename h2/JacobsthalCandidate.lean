-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalHarvest

@[expose] public section

open Finset

namespace Jacobsthal.Cartesian

noncomputable def discrepancy (width : ℕ) (table : ℕ → ℕ) (prime candidate : ℕ)
    (part : Finset ℕ) :=
  (∑ point ∈ (range width).filter (fun point ↦ point % prime = candidate),
    Square.hit table point part) - ((width : ℝ) / prime) * Square.reference part

theorem discrepancy_true (width : ℕ) (table : ℕ → ℕ) (prime : ℕ) (part : Finset ℕ) :
    discrepancy width table prime (table prime % prime) part = Square.err width table prime part := rfl

theorem discrepancy_congr {width prime candidate : ℕ} {left right : ℕ → ℕ} {part : Finset ℕ}
    (same : ∀ other ∈ part, left other % other = right other % other) :
    discrepancy width left prime candidate part = discrepancy width right prime candidate part := by
  unfold discrepancy
  apply congrArg (fun amount : ℝ ↦ amount - ((width : ℝ) / prime) * Square.reference part)
  apply sum_congr rfl
  intro point _
  have equal : (∀ other ∈ part, point % other = left other % other) ↔
      ∀ other ∈ part, point % other = right other % other := by
    refine forall_congr' fun other ↦ forall_congr' fun member ↦ ?_
    rw [same other member]
  simp only [Square.hit, equal]

theorem discrepancy_bound {width prime candidate : ℕ} {table : ℕ → ℕ} {part : Finset ℕ}
    (isPrime : Nat.Prime prime) (small : candidate < prime) (fresh : prime ∉ part)
    (valid : ∀ other ∈ part, Nat.Prime other) :
    |discrepancy width table prime candidate part| ≤ 1 := by
  have same : ∀ other ∈ part,
      table other % other = Function.update table prime candidate other % other := by
    intro other member
    have different : other ≠ prime := fun equal ↦ fresh (equal ▸ member)
    rw [Function.update_of_ne different]
  have actual := discrepancy_true width (Function.update table prime candidate) prime part
  rw [Function.update_self, Nat.mod_eq_of_lt small] at actual
  rw [discrepancy_congr same, actual]
  exact Square.err_bound isPrime fresh valid

end Jacobsthal.Cartesian
