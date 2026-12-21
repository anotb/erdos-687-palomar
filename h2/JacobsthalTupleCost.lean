-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalBinScale

@[expose] public section

open Real Finset

namespace Jacobsthal.Cartesian

theorem tuple_cost {slots : ℕ} (pool : Finset ℕ) (family : Finset (ℕ × (Fin slots → ℕ)))
    {top : ℝ} (pos : 0 < top)
    (valid : ∀ item ∈ family, 0 < item.1 ∧ (∀ index, item.2 index ∈ pool) ∧
      (item.1 : ℝ) * (∏ index, (item.2 index : ℝ)) ≤ top)
    (positive : ∀ prime ∈ pool, 0 < prime) :
    (family.card : ℝ) ≤ top * (∑ prime ∈ pool, (prime : ℝ)⁻¹) ^ slots := by
  let tuples := Fintype.piFinset (fun _ : Fin slots => pool)
  have lands : ∀ item ∈ family, item.2 ∈ tuples :=
    fun item member => Fintype.mem_piFinset.mpr (valid item member).2.1
  have count : (family.card : ℝ) = ∑ _item ∈ family, (1 : ℝ) := by simp
  rw [count, ← sum_fiberwise_of_maps_to (g := Prod.snd) lands,
    Finset.sum_pow' pool (fun prime => (prime : ℝ)⁻¹) slots, mul_sum]
  apply sum_le_sum
  intro tuple member
  let product := ∏ index, (tuple index : ℝ)
  have productPos : 0 < product := prod_pos fun index _ =>
    Nat.cast_pos.mpr (positive _ (Fintype.mem_piFinset.mp member index))
  have capacity : (family.filter fun item => item.2 = tuple).card ≤ ⌊top / product⌋₊ := by
    have size : (Ioc 0 ⌊top / product⌋₊).card = ⌊top / product⌋₊ := by
      rw [Nat.card_Ioc, Nat.sub_zero]
    refine le_trans ?_ size.le
    refine card_le_card_of_injOn (fun item => item.1) ?_ ?_
    · intro item present
      obtain ⟨listed, same⟩ := mem_filter.mp present
      obtain ⟨first, _, bound⟩ := valid item listed
      rw [same] at bound
      exact mem_Ioc.mpr ⟨first, Nat.le_floor ((le_div_iff₀ productPos).mpr bound)⟩
    · intro first left second right equal
      exact Prod.ext equal ((mem_filter.mp left).2.trans (mem_filter.mp right).2.symm)
  rw [sum_const, nsmul_eq_mul, mul_one, prod_inv_distrib, ← div_eq_mul_inv]
  exact (Nat.cast_le.mpr capacity).trans (Nat.floor_le (div_pos pos productPos).le)

end Jacobsthal.Cartesian
