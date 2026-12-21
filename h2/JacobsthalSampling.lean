-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalMarginal
public import JacobsthalList

@[expose] public section

open Finset

namespace Jacobsthal.Cartesian

variable {slots samples : ℕ} {allowed : Fin slots → Finset ℕ}

theorem sample_grid (ample : ∀ index, slots * samples ≤ (allowed index).card)
    (coherent : ∀ first second, allowed first = allowed second ∨ Disjoint (allowed first) (allowed second))
    (positive : 0 < samples) (score : (Fin slots → ℕ) → ℝ) {target : ℝ}
    (gain : (arrangements allowed).card * target ≤ ∑ tuple ∈ arrangements allowed, score tuple) :
    ∃ grid ∈ grids allowed (Fin samples),
      (samples : ℝ) ^ slots * target ≤ ∑ choice : Lists.Choice slots samples, score (read choice grid) := by
  have enough : (grids allowed (Fin samples)).Nonempty := by
    apply allocate
    intro cell
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ample cell.1
  have choices : (Fintype.card (Lists.Choice slots samples) : ℝ) = (samples : ℝ) ^ slots := by
    simp [Lists.Choice]
  have nonempty : (arrangements allowed).Nonempty := by
    obtain ⟨grid, member⟩ := enough
    exact ⟨_, read_mem (fun _ => (⟨0, positive⟩ : Fin samples)) member⟩
  have average (choice : Lists.Choice slots samples) :
      (grids allowed (Fin samples)).card * target ≤
        ∑ grid ∈ grids allowed (Fin samples), score (read choice grid) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr nonempty))
    rw [marginal coherent choice score, mul_left_comm]
    exact mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg _)
  by_contra! none
  have short := sum_lt_sum_of_nonempty enough none
  rw [sum_const, nsmul_eq_mul, sum_comm] at short
  have total := sum_le_sum (s := univ) (fun choice _ => average choice)
  rw [sum_const, card_univ, nsmul_eq_mul, choices, mul_left_comm] at total
  exact short.not_ge total

theorem sample_draw {boxes : Fin slots → ℝ} (positive : 0 < samples)
    (boxPos : ∀ index, 0 < boxes index)
    (valid : ∀ index, ∀ prime ∈ allowed index, boxes index ≤ prime ∧ Nat.Prime prime)
    (ample : ∀ index, slots * samples ≤ (allowed index).card)
    (coherent : ∀ first second, allowed first = allowed second ∨ Disjoint (allowed first) (allowed second))
    (score : (Fin slots → ℕ) → ℝ) {target : ℝ}
    (gain : (arrangements allowed).card * target ≤ ∑ tuple ∈ arrangements allowed, score tuple) :
    ∃ draw : Lists.Draw slots samples, draw.box = boxes ∧
      (∀ index pick, draw.modulus index pick ∈ allowed index) ∧
      (samples : ℝ) ^ slots * target ≤
        ∑ choice : Lists.Choice slots samples, score (fun index => draw.modulus index (choice index)) := by
  obtain ⟨grid, member, achieves⟩ := sample_grid ample coherent positive score gain
  obtain ⟨inside, injective⟩ := mem_arrangements.mp member
  let draw : Lists.Draw slots samples := {
    box := boxes
    modulus := fun index pick => grid (index, pick)
    pos := boxPos
    large := fun index pick => (valid index _ (inside (index, pick))).1
    prime := fun index pick => (valid index _ (inside (index, pick))).2
    distinct := fun _ _ _ _ equal => Prod.mk.inj (injective equal) }
  exact ⟨draw, rfl, fun index pick => inside (index, pick), achieves⟩

end Jacobsthal.Cartesian
