-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalSampling

@[expose] public section

open Finset

namespace Jacobsthal.Cartesian

variable {Item Key Tuple : Type} [DecidableEq Key] [DecidableEq Tuple]

noncomputable def groupValue (family : Finset Item) (key : Item → Key) (tuple : Item → Tuple)
    (value : Item → ℝ) (bucket : Key) (entry : Tuple) :=
  ∑ item ∈ family with key item = bucket ∧ tuple item = entry, value item

theorem groupValue_eq {family : Finset Item} {key : Item → Key} {tuple : Item → Tuple}
    (value : Item → ℝ) (unique : ∀ left ∈ family, ∀ right ∈ family,
      key left = key right → tuple left = tuple right → left = right)
    {bucket : Key} {entry : Tuple} {item : Item} (member : item ∈ family)
    (sameGroup : key item = bucket) (sameEntry : tuple item = entry) :
    groupValue family key tuple value bucket entry = value item := by
  unfold groupValue
  refine sum_eq_single_of_mem item (mem_filter.mpr ⟨member, sameGroup, sameEntry⟩) ?_
  intro other present distinct
  obtain ⟨listed, equalGroup, equalEntry⟩ := mem_filter.mp present
  exact (distinct (unique other listed item member (equalGroup.trans sameGroup.symm)
    (equalEntry.trans sameEntry.symm))).elim

theorem groupValue_zero {family : Finset Item} {key : Item → Key} {tuple : Item → Tuple}
    (value : Item → ℝ) {bucket : Key} {entry : Tuple}
    (absent : ¬∃ item ∈ family, key item = bucket ∧ tuple item = entry) :
    groupValue family key tuple value bucket entry = 0 := by
  unfold groupValue
  refine sum_eq_zero fun item member ↦ ?_
  obtain ⟨listed, equal⟩ := mem_filter.mp member
  exact (absent ⟨item, listed, equal⟩).elim

theorem group_choice (family : Finset Item) (key : Item → Key) (tuple : Item → Tuple)
    (options : Key → Finset Tuple) (value : Item → ℝ) {target : ℝ}
    (nonempty : family.Nonempty) (fits : ∀ item ∈ family, tuple item ∈ options (key item))
    (large : (∑ bucket ∈ family.image key, ((options bucket).card : ℝ)) * target ≤
      ∑ item ∈ family, value item) :
    ∃ bucket ∈ family.image key, (options bucket).card * target ≤
      ∑ entry ∈ options bucket, groupValue family key tuple value bucket entry := by
  have total : (∑ bucket ∈ family.image key, ∑ entry ∈ options bucket,
      groupValue family key tuple value bucket entry) = ∑ item ∈ family, value item := by
    have groups : ∀ item ∈ family, key item ∈ family.image key := fun _ ↦ mem_image_of_mem key
    rw [← sum_fiberwise_of_maps_to groups value]
    apply sum_congr rfl
    intro bucket _
    have entries : ∀ item ∈ family.filter (fun item ↦ key item = bucket), tuple item ∈ options bucket := by
      intro item member
      obtain ⟨listed, equal⟩ := mem_filter.mp member
      rw [← equal]
      exact fits item listed
    simpa only [groupValue, filter_filter] using sum_fiberwise_of_maps_to entries value
  by_contra! short
  have strict := sum_lt_sum_of_nonempty (nonempty.image key) short
  rw [total, ← sum_mul] at strict
  exact strict.not_ge large

end Jacobsthal.Cartesian
