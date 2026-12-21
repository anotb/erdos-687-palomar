-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBinScale

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Jacobsthal.Cartesian

open Denominator

abbrev GroupKey (slots : ℕ) := ℕ × (Fin slots → ℕ)

def levels {slots : ℕ} (tuple : Fin slots → ℕ) := fun slot => index (tuple slot)

def options {slots : ℕ} (key : GroupKey slots) :=
  arrangements fun slot => box (key.2 slot)

def factors {slots : ℕ} (tuple : Fin slots → ℕ) := univ.image tuple

def chooseTuple (ell : ℝ) (part : Finset ℕ) : Fin (depth ell) → ℕ :=
  if possible : ∃ tuple : Fin (depth ell) → ℕ,
      Function.Injective tuple ∧ factors tuple ⊆ part ∩ supply ell then
    possible.choose
  else fun _ => 0

def key (ell : ℝ) (part : Finset ℕ) : GroupKey (depth ell) :=
  (Square.modulus (part \ factors (chooseTuple ell part)), levels (chooseTuple ell part))

variable {chosen part : Finset ℕ} {ell height top : ℝ}

theorem tuple_spec (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ Square.retained chosen ell (height - top)) :
    Function.Injective (chooseTuple ell part) ∧ factors (chooseTuple ell part) ⊆ part ∩ supply ell := by
  obtain ⟨picks, sub, count⟩ := exists_subset_card_eq (Square.slot_count eligible large member)
  let enum : Fin (depth ell) ≃ ↥picks :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, count] : Fintype.card ↥picks = depth ell)).symm
  have possible : ∃ tuple : Fin (depth ell) → ℕ,
      Function.Injective tuple ∧ factors tuple ⊆ part ∩ supply ell := by
    refine ⟨fun slot => (enum slot).val, Subtype.val_injective.comp enum.injective, ?_⟩
    intro prime present
    obtain ⟨slot, _, rfl⟩ := mem_image.mp present
    exact sub (enum slot).property
  rw [chooseTuple, dite_eq_left possible]
  exact possible.choose_spec

theorem tuple_supply (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ Square.retained chosen ell (height - top)) (slot : Fin (depth ell)) :
    chooseTuple ell part slot ∈ supply ell :=
  (mem_inter.mp ((tuple_spec eligible large member).2 (mem_image_of_mem _ (mem_univ slot)))).2

theorem tuple_fits (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ Square.retained chosen ell (height - top)) :
    chooseTuple ell part ∈ options (key ell part) :=
  mem_arrangements.mpr ⟨fun slot => assigned (supply_mem (tuple_supply eligible large member slot)).1,
    (tuple_spec eligible large member).1⟩

theorem unpack (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ Square.retained chosen ell (height - top)) :
    (key ell part).1.primeFactors ∪ factors (chooseTuple ell part) = part := by
  have inside := Square.active_inside (mem_filter.mp member).1
  have subset : factors (chooseTuple ell part) ⊆ part :=
    (tuple_spec eligible large member).2.trans inter_subset_left
  unfold key
  rw [Square.modulus_factors (sdiff_subset.trans inside), sdiff_union_of_subset subset]

theorem original_size (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ Square.retained chosen ell (height - top)) :
    ((key ell part).1 : ℝ) * (∏ slot, (chooseTuple ell part slot : ℝ)) = Square.size part := by
  obtain ⟨injective, inside⟩ := tuple_spec eligible large member
  have subset := inside.trans inter_subset_left
  rw [Square.size_prod, ← prod_sdiff subset, factors, prod_image injective.injOn]
  change (Square.modulus _ : ℝ) * _ = _
  rw [Square.modulus, Nat.cast_prod]
  rfl

theorem option_level {slots : ℕ} {entry : Fin slots → ℕ} {group : GroupKey slots}
    (member : entry ∈ options group) : levels entry = group.2 := by
  funext slot
  have located := (mem_arrangements.mp member).1 slot
  have origin := assigned (mem_bin.mp located).1
  have bounds := mem_bin.mp located
  have original := mem_bin.mp origin
  have order (lower upper : ℕ) (before : lower < upper) : base lower + gap ≤ base upper := by
    have smaller : (lower : ℝ) + 1 ≤ upper := by exact_mod_cast before
    unfold base
    linarith only [mul_le_mul_of_nonneg_right smaller (by linarith [gap_large] : 0 ≤ gap)]
  change index (entry slot) = group.2 slot
  rcases lt_trichotomy (index (entry slot)) (group.2 slot) with low | same | high
  · exact (bounds.2.1.not_ge (original.2.2.trans (order _ _ low))).elim
  · exact same
  exact (original.2.1.not_ge (bounds.2.2.trans (order _ _ high))).elim

end Jacobsthal.Cartesian
