-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPanelGain

@[expose] public section

open Finset

namespace Jacobsthal.Square

noncomputable def sign (part : Finset ℕ) := ∏ prime ∈ part, (-(prime : ℝ))

noncomputable def main (left right : Finset ℕ) :=
  ∑ first ∈ left.powerset, ∑ second ∈ right.powerset,
    sign first * sign second * (∏ prime ∈ first ∪ second, (prime : ℝ))⁻¹

private noncomputable def entry (first second : Finset ℕ) :=
  sign first * sign second * (∏ prime ∈ first ∪ second, (prime : ℝ))⁻¹

private theorem main_eq (left right : Finset ℕ) :
    main left right = ∑ first ∈ left.powerset, ∑ second ∈ right.powerset, entry first second := rfl

private theorem entry_comm (first second : Finset ℕ) : entry first second = entry second first := by
  rw [entry, entry, union_comm, mul_comm (sign first)]

private theorem main_comm (left right : Finset ℕ) : main left right = main right left := by
  rw [main_eq, main_eq, sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ entry_comm _ _

private theorem sign_insert {prime : ℕ} {part : Finset ℕ} (fresh : prime ∉ part) :
    sign (insert prime part) = -(prime : ℝ) * sign part := by
  rw [sign, prod_insert fresh, sign]

private theorem entry_insert {prime : ℕ} {first second : Finset ℕ}
    (pos : 0 < prime) (left : prime ∉ first) (right : prime ∉ second) :
    entry (insert prime first) second = -entry first second := by
  have fresh : prime ∉ first ∪ second := by simp [left, right]
  have nonzero : (prime : ℝ) ≠ 0 := (Nat.cast_pos.mpr pos).ne'
  rw [entry, sign_insert left, insert_union, prod_insert fresh, mul_inv]
  calc
    _ = -((prime : ℝ) * (prime : ℝ)⁻¹) * entry first second := by unfold entry; ring
    _ = _ := by rw [mul_inv_cancel₀ nonzero, neg_one_mul]

private theorem off_diagonal {left right : Finset ℕ} (positive : ∀ prime ∈ left, 0 < prime)
    (missing : ¬left ⊆ right) : main left right = 0 := by
  obtain ⟨prime, present, absent⟩ := Finset.not_subset.mp missing
  have fresh := left.notMem_erase prime
  rw [main_eq, ← insert_erase present, sum_powerset_insert fresh, ← sum_add_distrib]
  apply sum_eq_zero
  intro first firstMem
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro second secondMem
  rw [entry_insert (positive prime present) (notMem_of_mem_powerset_of_notMem firstMem fresh)
    (notMem_of_mem_powerset_of_notMem secondMem absent), add_neg_cancel]

private theorem diagonal_insert {part : Finset ℕ} {prime : ℕ} (pos : 0 < prime)
    (fresh : prime ∉ part) :
    main (insert prime part) (insert prime part) = ((prime : ℝ) - 1) * main part part := by
  simp only [main_eq, sum_powerset_insert fresh, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro first firstMem
  apply sum_congr rfl
  intro second secondMem
  have left := notMem_of_mem_powerset_of_notMem firstMem fresh
  have right := notMem_of_mem_powerset_of_notMem secondMem fresh
  have cross : entry first (insert prime second) = -entry first second := by
    rw [entry_comm, entry_insert pos right left, entry_comm second first]
  have both : entry (insert prime first) (insert prime second) =
      -(prime : ℝ) * entry (insert prime first) second := by
    have present : prime ∈ insert prime first ∪ second := mem_union.mpr (Or.inl (mem_insert_self _ _))
    rw [entry, entry, sign_insert right, union_insert, insert_eq_of_mem present]
    ring
  rw [both, cross, entry_insert pos left right]
  ring

private theorem diagonal (part : Finset ℕ) (positive : ∀ prime ∈ part, 0 < prime) :
    main part part = ∏ prime ∈ part, ((prime : ℝ) - 1) := by
  induction part using Finset.induction_on with
  | empty => simp [main, sign]
  | @insert prime rest fresh previous =>
    rw [diagonal_insert (positive prime (mem_insert_self _ _)) fresh, prod_insert fresh,
      previous (fun _ member ↦ positive _ (mem_insert_of_mem member))]

theorem orthogonal {left right : Finset ℕ} (leftPos : ∀ prime ∈ left, 0 < prime)
    (rightPos : ∀ prime ∈ right, 0 < prime) :
    main left right = if left = right then ∏ prime ∈ left, ((prime : ℝ) - 1) else 0 := by
  by_cases same : left = right
  · rw [ite_eq_left same, ← same]
    exact diagonal left leftPos
  rw [ite_eq_right same]
  by_cases forward : left ⊆ right
  · rw [main_comm]
    exact off_diagonal rightPos (fun back ↦ same (Finset.Subset.antisymm forward back))
  exact off_diagonal leftPos forward

end Jacobsthal.Square
