-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPacking
public import JacobsthalTupleCost

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator

def reservoir (ell : ℝ) := Mertens.through (exp (0.008 * ell) + gap)

variable {chosen part : Finset ℕ} {ell height top : ℝ}

theorem replacement (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ Square.retained chosen ell (height - top))
    {tuple : Fin (depth ell) → ℕ} (valid : tuple ∈ options (key ell part)) :
    0 < (key ell part).1 ∧ (∀ slot, tuple slot ∈ reservoir ell) ∧
      ((key ell part).1 : ℝ) * (∏ slot, (tuple slot : ℝ)) ≤
        exp (height - top + gain ell + (depth ell : ℝ) * gap) := by
  have bounds (slot : Fin (depth ell)) :
      Nat.Prime (tuple slot) ∧ log (tuple slot) ≤ log (chooseTuple ell part slot) + gap := by
    obtain ⟨isPrime, _, high⟩ := mem_bin.mp ((mem_arrangements.mp valid).1 slot)
    have origin := (mem_arrangements.mp (tuple_fits eligible large member)).1 slot
    exact ⟨isPrime, high.trans (add_le_add_left (mem_bin.mp origin).2.1.le _)⟩
  refine ⟨Square.modulus_pos (sdiff_subset.trans (Square.active_inside (mem_filter.mp member).1)), ?_, ?_⟩
  · intro slot
    exact Mertens.through_mem.mpr ⟨(bounds slot).1, (bounds slot).2.trans
      (add_le_add_left (supply_mem (tuple_supply eligible large member slot)).2.2 _)⟩
  have compare (slot : Fin (depth ell)) : (tuple slot : ℝ) ≤ chooseTuple ell part slot * exp gap := by
    have pos := Nat.cast_pos (α := ℝ) |>.mpr (supply_mem (tuple_supply eligible large member slot)).1.pos
    have high := exp_le_exp.mpr (bounds slot).2
    rw [exp_add, exp_log pos, exp_log (Nat.cast_pos.mpr (bounds slot).1.pos)] at high
    exact high
  refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun slot _ => Nat.cast_nonneg (tuple slot))
    (fun slot _ => compare slot)) (Nat.cast_nonneg _)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc,
    original_size eligible large member, ← exp_nat_mul, exp_add]
  exact mul_le_mul_of_nonneg_right (Square.active_bound eligible (mem_filter.mp member).1) (exp_pos _).le

theorem catalog (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell) :
    (∑ group ∈ (Square.retained chosen ell (height - top)).image (key ell),
      ((options group).card : ℝ)) ≤
      exp (height - top + gain ell + (depth ell : ℝ) * gap) *
        (∑ prime ∈ reservoir ell, (prime : ℝ)⁻¹) ^ depth ell := by
  let groups := (Square.retained chosen ell (height - top)).image (key ell)
  let all := groups.sigma (fun group => options group)
  let pack := fun item : Σ _group : GroupKey (depth ell), (Fin (depth ell) → ℕ) =>
    (item.1.1, item.2)
  have inj : Set.InjOn pack ↑all := by
    rintro ⟨first, left⟩ firstMem ⟨second, right⟩ secondMem same
    change (first.1, left) = (second.1, right) at same
    obtain ⟨head, rfl⟩ := Prod.mk.inj same
    have one : levels left = first.2 := option_level (mem_sigma.mp firstMem).2
    have two : levels left = second.2 := option_level (mem_sigma.mp secondMem).2
    have equal := Prod.ext head (one.symm.trans two)
    subst second
    rfl
  rw [← Nat.cast_sum, ← card_sigma, ← card_image_of_injOn inj]
  refine tuple_cost _ _ (exp_pos _) ?_ (fun _ member => (Mertens.through_mem.mp member).1.pos)
  intro item present
  obtain ⟨⟨group, tuple⟩, source, rfl⟩ := mem_image.mp present
  obtain ⟨groupIn, valid⟩ := mem_sigma.mp source
  change group ∈ groups at groupIn
  obtain ⟨sourcePart, sourceMem, rfl⟩ := mem_image.mp groupIn
  exact replacement eligible large sourceMem valid

end Jacobsthal.Cartesian
