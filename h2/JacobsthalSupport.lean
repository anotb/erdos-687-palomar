-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalGrouped
public import JacobsthalMissingPrime

@[expose] public section

open Finset Real

noncomputable section

namespace Jacobsthal.Square

open Denominator

def active (chosen : Finset ℕ) :=
  (poolOf chosen).powerset.filter (fun part => coefficient chosen part ≠ 0)

def size (part : Finset ℕ) := (modulus part : ℝ)

theorem size_prod (part : Finset ℕ) : size part = ∏ prime ∈ part, (prime : ℝ) := by
  rw [size, modulus, Nat.cast_prod]

theorem active_sum (chosen : Finset ℕ) (read : Finset ℕ → ℝ) :
    (∑ part ∈ active chosen, coefficient chosen part * read part) = square chosen read := by
  rw [← grouped, active]
  exact sum_filter_of_ne fun _ _ nonzero => (mul_ne_zero_iff.mp nonzero).1

theorem active_inside {chosen part : Finset ℕ} (present : part ∈ active chosen) :
    part ⊆ poolOf chosen := mem_powerset.mp (mem_filter.mp present).1

private theorem weight_source {chosen part : Finset ℕ} (nonzero : weight chosen part ≠ 0) :
    ∃ divisor ∈ chosen, part ⊆ divisor.primeFactors := by
  unfold weight at nonzero
  obtain ⟨divisor, present, _⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp nonzero).2
  exact ⟨divisor, mem_filter.mp present⟩

theorem active_source {chosen part : Finset ℕ} (present : part ∈ active chosen) :
    ∃ left ∈ chosen, ∃ right ∈ chosen, part ⊆ left.primeFactors ∪ right.primeFactors := by
  have nonzero := (mem_filter.mp present).2
  unfold coefficient at nonzero
  obtain ⟨factors, cover, product⟩ := exists_ne_zero_of_sum_ne_zero nonzero
  obtain ⟨left, first, leftSub⟩ := weight_source (mul_ne_zero_iff.mp product).1
  obtain ⟨right, second, rightSub⟩ := weight_source (mul_ne_zero_iff.mp product).2
  refine ⟨left, first, right, second, ?_⟩
  rw [← (mem_filter.mp cover).2]
  exact union_subset_union leftSub rightSub

theorem product_bound {chosen : Finset ℕ} {ell height top : ℝ}
    (eligible : Extension ell height top chosen) {left right : ℕ}
    (first : left ∈ chosen) (second : right ∈ chosen) :
    (left : ℝ) * right ≤ exp (height - top + gain ell) := by
  have upper (divisor : ℕ) (member : divisor ∈ chosen) :
      (divisor : ℝ) ≤ exp ((height - top) / 2 + gain ell / 2) :=
    (Nat.cast_le.mpr (eligible.support divisor member).small).trans (Nat.floor_le (exp_pos _).le)
  refine (mul_le_mul (upper left first) (upper right second) (Nat.cast_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem active_bound {chosen part : Finset ℕ} {ell height top : ℝ}
    (eligible : Extension ell height top chosen) (present : part ∈ active chosen) :
    size part ≤ exp (height - top + gain ell) := by
  obtain ⟨left, first, right, second, inside⟩ := active_source present
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero (eligible.support left first).squarefree.ne_zero)
    (Nat.pos_of_ne_zero (eligible.support right second).squarefree.ne_zero)
  refine le_trans ?_ (product_bound eligible first second)
  unfold size
  exact_mod_cast Nat.le_of_dvd pos (modulus_dvd inside)

theorem active_error {chosen part : Finset ℕ} {ell height : ℝ} {start prime : ℕ}
    (eligible : Extension ell height (log start) chosen) (present : part ∈ active chosen)
    (member : prime ∈ Signed.Boundary.block start) (width : ℕ) (table : ℕ → ℕ) :
    |err width table prime part| ≤ 1 := by
  obtain ⟨low, high, isPrime⟩ := Signed.Boundary.mem_block.mp member
  refine err_bound isPrime ?_ (fun _ inside => pool_prime (active_inside present inside))
  intro inside
  obtain ⟨divisor, source, factor⟩ := mem_biUnion.mp (active_inside present inside)
  exact (Nat.le_of_mem_primeFactors factor).not_gt ((below_start (by omega) eligible divisor source).trans low)

end Jacobsthal.Square
