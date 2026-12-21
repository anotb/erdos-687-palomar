-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCoeffMoment
public import JacobsthalSupport
public import JacobsthalTailSplit

@[expose] public section

open Finset Real

noncomputable section

namespace Jacobsthal.Square

open Denominator

def retained (chosen : Finset ℕ) (ell span : ℝ) :=
  kept (active chosen) size (coefficient chosen) (exp (span - 100 * ell)) (exp (gain ell / 20))

theorem low_moment {chosen : Finset ℕ} {ell span : ℝ}
    (free : ∀ divisor ∈ chosen, Squarefree divisor) (positive : 0 ≤ ell)
    (light : load chosen ≤ 2 * ell) :
    (∑ part ∈ active chosen with size part ≤ exp (span - 100 * ell), |coefficient chosen part|) ≤
      exp (span - ell) := by
  let family := (active chosen).filter (fun part => size part ≤ exp (span - 100 * ell))
  have estimate := coefficient_moment free family 1 (exp_pos (span - 100 * ell)).le
    (fun _ present => active_inside (mem_filter.mp present).1)
    (fun part present => by rw [← size_prod]; exact (mem_filter.mp present).2)
  simp only [pow_one] at estimate
  refine estimate.trans ?_
  rw [← exp_add, exp_le_exp]
  norm_num [cost]
  linarith

theorem high_moment {chosen : Finset ℕ} {ell height top : ℝ}
    (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (light : load chosen ≤ 2 * ell) :
    (∑ part ∈ active chosen, |coefficient chosen part| ^ (21 + 1)) ≤
      exp (height - top - ell) * exp (gain ell / 20) ^ 21 := by
  have free := fun divisor member => (eligible.support divisor member).squarefree
  have estimate := coefficient_moment free (active chosen) 22 (exp_pos (height - top + gain ell)).le
    (fun _ present => active_inside present)
    (fun part present => by rw [← size_prod]; exact active_bound eligible present)
  refine estimate.trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  norm_num [cost, gain]
  nlinarith only [light, large, mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ ell)]

theorem truncate {chosen : Finset ℕ} {ell height top : ℝ}
    (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (light : load chosen ≤ 2 * ell) (read : Finset ℕ → ℝ)
    (bounded : ∀ part ∈ active chosen, |read part| ≤ 1) :
    square chosen read ≤
      (∑ part ∈ retained chosen ell (height - top), coefficient chosen part * read part) +
        2 * exp (height - top - ell) := by
  rw [← active_sum]
  exact tail_split (active chosen) size (coefficient chosen) read (exp_pos _) bounded
    (low_moment (fun _ member => (eligible.support _ member).squarefree) (by linarith) light)
    (high_moment eligible large light)

end Jacobsthal.Square
