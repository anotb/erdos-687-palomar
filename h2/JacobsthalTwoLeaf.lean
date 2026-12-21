-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalCenterPaths

@[expose] public section

open Real Finset
open scoped Classical

namespace Jacobsthal.Signed.Node

open Envelope

private theorem leaf_of_branch {parent child : Node} {bottom : ℝ} {prime : ℕ}
    (active : ¬parent.stopped) (member : prime ∈ parent.branches bottom)
    (below : child ∈ leaves bottom (parent.next prime)) : child ∈ leaves bottom parent := by
  rw [leaves, ite_eq_right active]
  exact List.mem_flatMap.mpr ⟨⟨prime, member⟩, mem_toList.mpr (mem_attach _ _), below⟩

theorem two_leaf {width first second : ℕ} {bottom : ℝ} (residue : ℕ → ℕ)
    (one : first.Prime) (two : second.Prime) (low : bottom ≤ log second)
    (order : log second < log first) (fits : 3 * log first < log width)
    (returns : log width ≤ log first + 4 * log second) :
    ((root width residue).next first).next second ∈ leaves bottom (root width residue) := by
  have start : ¬(root width residue).stopped := fun stopped => stopped.1 rfl
  have middle : ¬((root width residue).next first).stopped := by
    simp [stopped, Node.next, root]
  have firstIn : first ∈ (root width residue).branches bottom := by
    refine mem_band.mpr ⟨one, low.trans order.le, ?_⟩
    change log first < log width / 3
    linarith only [fits]
  have secondIn : second ∈ ((root width residue).next first).branches bottom :=
    mem_band.mpr ⟨two, low, order⟩
  have last : (((root width residue).next first).next second).stopped := by
    refine ⟨?_, rfl, ?_⟩
    · change 1 * first * second ≠ 1
      rw [one_mul]
      exact (one.one_lt.trans_le (Nat.le_mul_of_pos_right _ two.pos)).ne'
    · change log width - log first - log second ≤ 3 * log second
      linarith only [returns]
  refine leaf_of_branch start firstIn (leaf_of_branch middle secondIn ?_)
  rw [leaves, ite_eq_left last, List.mem_singleton]

theorem two_slot {width first second : ℕ} {bottom : ℝ} (residue : ℕ → ℕ)
    (one : first.Prime) (two : second.Prime) (low : bottom ≤ log second)
    (order : log second < log first) (fits : 3 * log first < log width)
    (returns : log width ≤ log first + 4 * log second) :
    ∃ index : Slots width bottom residue,
      endpoint index = ((root width residue).next first).next second ∧
      (endpoint index).frame.divisor = first * second := by
  obtain ⟨index, found⟩ := List.mem_iff_get.mp (two_leaf residue one two low order fits returns)
  refine ⟨index, found, ?_⟩
  rw [endpoint, found]
  change 1 * first * second = first * second
  rw [one_mul]

end Jacobsthal.Signed.Node
