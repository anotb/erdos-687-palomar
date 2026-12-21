-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSigned

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Signed

def diff (profile : Profile) (upper : Bool) (height top : ℝ) : ℝ :=
  (height ^ 2 / 2) * polarity upper * (profile upper (height / top) / height -
    profile upper ((height + 1) / top) / (height + 1))

private theorem diff_model (profile : Profile) (upper : Bool) {height : ℝ} (top : ℝ)
    (positive : 0 < height) :
    diff profile upper height top = (height ^ 2 / 2) * polarity upper *
      (model profile upper height top / height ^ 2 -
        model profile upper (height + 1) top / (height + 1) ^ 2) := by
  unfold diff model
  field_simp

theorem diff_transfer (profile : Profile) (upper : Bool) {height bottom top : ℝ}
    (positive : 0 < height) (margin : 2 * top ≤ height) :
    (∑ prime ∈ band bottom top, weight height prime *
      diff profile (!upper) (childHeight height prime) (log prime)) -
    diff profile upper height top =
      -diff profile upper height bottom - (height ^ 2 / 2) *
        (mainError profile upper height bottom top / height ^ 2 -
         mainError profile upper (height + 1) bottom top / (height + 1) ^ 2) := by
  have split : (∑ prime ∈ band bottom top, weight height prime *
      diff profile (!upper) (childHeight height prime) (log prime)) =
      -(height ^ 2 / 2) * polarity upper *
        ((∑ prime ∈ band bottom top, weight height prime *
            model profile (!upper) (childHeight height prime) (log prime)) / height ^ 2 -
         (∑ prime ∈ band bottom top, weight (height + 1) prime *
            model profile (!upper) (childHeight (height + 1) prime) (log prime)) /
            (height + 1) ^ 2) := by
    rw [sum_div, sum_div, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun prime present => ?_
    obtain ⟨isPrime, _, below⟩ := mem_band.mp present
    have core : 0 < childHeight height prime := by
      unfold childHeight
      linarith
    have shifted : childHeight (height + 1) prime = childHeight height prime + 1 := by
      unfold childHeight
      ring
    have prime_pos : 0 < (prime : ℝ) := Nat.cast_pos.mpr isPrime.pos
    rw [diff_model _ _ _ core, flip, weight, weight, shifted]
    field_simp
  rw [split, diff_model _ _ _ positive, diff_model _ _ _ positive, mainError, mainError]
  ring

end Jacobsthal.Signed
