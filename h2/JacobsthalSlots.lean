-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalTruncate

@[expose] public section

open Finset Real

noncomputable section

namespace Jacobsthal.Square

open Denominator

theorem slot_count {chosen part : Finset ℕ} {ell height top : ℝ}
    (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ retained chosen ell (height - top)) :
    depth ell ≤ (part ∩ supply ell).card := by
  obtain ⟨present, above, _, _⟩ := mem_filter.mp member
  obtain ⟨left, first, right, second, inside⟩ := active_source present
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero (eligible.support left first).squarefree.ne_zero)
    (Nat.pos_of_ne_zero (eligible.support right second).squarefree.ne_zero)
  have high : exp (height - top - 100 * ell) < (left : ℝ) * right :=
    above.trans_le (by unfold size; exact_mod_cast Nat.le_of_dvd pos (modulus_dvd inside))
  have forced : ∀ prime ∈ supply ell, prime ∈ left.primeFactors ∪ right.primeFactors → prime ∈ part := by
    intro prime supplied belongs
    by_contra outside
    have lower := (eligible.primes prime supplied).2.1
    have primePos := Nat.cast_pos (α := ℝ) |>.mpr (eligible.primes prime supplied).1.pos
    have bigger : exp (10 * gain ell) < prime := (lt_log_iff_exp_lt primePos).mp lower
    have upper : (prime : ℝ) * size part ≤ (left : ℝ) * right := by
      unfold size
      exact_mod_cast Nat.le_of_dvd pos (missing_dvd inside belongs outside)
    have clash := (mul_lt_mul_of_pos_right bigger (lt_trans (exp_pos _) above)).trans_le
      (upper.trans (product_bound eligible first second))
    have small := (mul_lt_mul_of_pos_left above (exp_pos (10 * gain ell))).trans clash
    rw [← exp_add, exp_lt_exp] at small
    unfold gain at small
    nlinarith only [small, large, mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ ell)]
  let limit := cutoff ell ((height - top) / 2)
  have either : limit < left ∨ limit < right := by
    by_contra! both
    have small (value : ℕ) (below : value ≤ limit) :
        (value : ℝ) ≤ exp ((height - top) / 2 - 100 * ell) :=
      (Nat.cast_le.mpr below).trans (Nat.floor_le (exp_pos _).le)
    have clash := high.trans_le (mul_le_mul (small left both.1) (small right both.2)
      (Nat.cast_nonneg _) (exp_pos _).le)
    rw [← exp_add, exp_lt_exp] at clash
    linarith
  have count (divisor : ℕ) (source : divisor ∈ chosen) (big : limit < divisor)
      (included : divisor.primeFactors ⊆ left.primeFactors ∪ right.primeFactors) :
      depth ell ≤ (part ∩ supply ell).card := by
    refine ((eligible.support divisor source).supported big).trans (card_le_card ?_)
    intro prime listed
    obtain ⟨supplied, divides⟩ := mem_filter.mp listed
    have factor := (eligible.primes prime supplied).1.mem_primeFactors divides
      (eligible.support divisor source).squarefree.ne_zero
    exact mem_inter.mpr ⟨forced prime supplied (included factor), supplied⟩
  exact either.elim (fun big => count left first big subset_union_left)
    (fun big => count right second big subset_union_right)

theorem slots {chosen part : Finset ℕ} {ell height top : ℝ}
    (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ retained chosen ell (height - top)) :
    ∃ picks ⊆ part, picks.card = depth ell ∧
      (∀ prime ∈ picks, Nat.Prime prime ∧ 10 * gain ell < log prime) ∧
        size picks ≤ exp (height / 100) := by
  obtain ⟨picks, sub, count⟩ := exists_subset_card_eq (slot_count eligible large member)
  have source (prime : ℕ) (inside : prime ∈ picks) := eligible.primes prime (mem_inter.mp (sub inside)).2
  refine ⟨picks, fun _ inside => (mem_inter.mp (sub inside)).1, count,
    fun prime inside => ⟨(source prime inside).1, (source prime inside).2.1⟩, ?_⟩
  rw [size_prod]
  refine (prod_le_prod₀ (g := fun _ => exp (height / (100 * (depth ell : ℝ))))
    (fun prime _ => Nat.cast_nonneg prime) (fun prime inside =>
      (log_le_iff_le_exp (Nat.cast_pos.mpr (source prime inside).1.pos)).mp
        (source prime inside).2.2)).trans_eq ?_
  rw [prod_const, count, ← exp_nat_mul]
  have pos : 0 < (depth ell : ℝ) := Nat.cast_pos.mpr eligible.slots
  congr 1
  field_simp

end Jacobsthal.Square
