-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCandidate
public import JacobsthalHitRate

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator Signed.Boundary

def entry (chosen : Finset ℕ) (ell : ℝ) (width start : ℕ) (table : ℕ → ℕ)
    (group : GroupKey (depth ell)) (tuple : Fin (depth ell) → ℕ) (prime candidate : ℕ) :=
  groupValue (family chosen ell width start) (key ell) (chooseTuple ell)
    (fun part => Square.coefficient chosen part * discrepancy width table prime candidate part)
    group tuple

def selected {ell : ℝ} (draw : Lists.Draw (depth ell) (samples ell))
    (choice : Lists.Choice (depth ell) (samples ell)) := fun slot => draw.modulus slot (choice slot)

def score (chosen : Finset ℕ) (ell : ℝ) (width start : ℕ) (table : ℕ → ℕ)
    (group : GroupKey (depth ell)) (draw : Lists.Draw (depth ell) (samples ell))
    (prime candidate : ℕ) :=
  (∑ choice, entry chosen ell width start table group (selected draw choice) prime candidate) /
    (samples ell : ℝ) ^ depth ell

variable {chosen : Finset ℕ} {ell : ℝ} {width start prime candidate : ℕ} {table : ℕ → ℕ}
  {group : GroupKey (depth ell)} {draw : Lists.Draw (depth ell) (samples ell)}

theorem key_unique (eligible : Extension ell (log width) (log start) chosen) (large : 10 ^ 24 ≤ ell)
    (left : Finset ℕ) (first : left ∈ family chosen ell width start)
    (right : Finset ℕ) (second : right ∈ family chosen ell width start)
    (same : key ell left = key ell right) (equal : chooseTuple ell left = chooseTuple ell right) :
    left = right := by
  have one := unpack eligible large first
  rw [same, equal, unpack eligible large second] at one
  exact one.symm

theorem entry_limit (eligible : Extension ell (log width) (log start) chosen) (large : 10 ^ 24 ≤ ell)
    (member : prime ∈ block start) (small : candidate < prime) (tuple : Fin (depth ell) → ℕ) :
    |entry chosen ell width start table group tuple prime candidate| ≤ exp (gain ell / 20) := by
  unfold entry
  by_cases possible : ∃ part ∈ family chosen ell width start,
      key ell part = group ∧ chooseTuple ell part = tuple
  · obtain ⟨part, present, same, equal⟩ := possible
    rw [groupValue_eq _ (key_unique eligible large) present same equal, abs_mul]
    obtain ⟨active, _, _, limited⟩ := mem_filter.mp present
    have inside := Square.active_inside active
    obtain ⟨low, high, isPrime⟩ := mem_block.mp member
    have fresh : prime ∉ part := by
      intro divides
      obtain ⟨divisor, source, factor⟩ := mem_biUnion.mp (inside divides)
      exact (Nat.le_of_mem_primeFactors factor).not_gt
        ((Square.below_start (by omega) eligible divisor source).trans low)
    exact (mul_le_of_le_one_right (abs_nonneg _) (discrepancy_bound isPrime small fresh
      (fun _ listed => Square.pool_prime (inside listed)))).trans limited
  rw [groupValue_zero _ possible, abs_zero]
  exact (exp_pos _).le

theorem score_limit (eligible : Extension ell (log width) (log start) chosen) (large : 10 ^ 24 ≤ ell)
    (member : prime ∈ block start) (small : candidate < prime) :
    |score chosen ell width start table group draw prime candidate| ≤ exp (gain ell / 20) := by
  have positive := sample_pos (ell := ell) (by linarith)
  have count : (Fintype.card (Lists.Choice (depth ell) (samples ell)) : ℝ) =
      (samples ell : ℝ) ^ depth ell := by simp [Lists.Choice]
  rw [score, abs_div, abs_of_pos (by positivity : 0 < (samples ell : ℝ) ^ depth ell),
    div_le_iff₀ (by positivity), mul_comm, ← count, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => entry_limit eligible large member small _)

theorem score_total (chosen : Finset ℕ) (ell : ℝ) (width start : ℕ) (table : ℕ → ℕ)
    (group : GroupKey (depth ell)) (draw : Lists.Draw (depth ell) (samples ell)) :
    (∑ prime ∈ block start, score chosen ell width start table group draw prime (table prime % prime)) =
      (∑ choice, bucketScore chosen ell width start table group (selected draw choice)) /
        (samples ell : ℝ) ^ depth ell := by
  unfold score
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro choice _
  unfold entry bucketScore groupValue payoff term
  rw [sum_comm]
  rfl

end Jacobsthal.Cartesian
