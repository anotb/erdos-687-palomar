-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalProgression

@[expose] public section

open Real Finset

namespace Jacobsthal.Cartesian

open Denominator

private theorem tuple_product_bound {chosen part : Finset ℕ} {ell height top : ℝ}
    (eligible : Extension ell height top chosen) (large : 10 ^ 24 ≤ ell)
    (member : part ∈ Square.retained chosen ell (height - top)) :
    (∏ slot, (chooseTuple ell part slot : ℝ)) ≤ exp (height / 100) := by
  have bound (slot : Fin (depth ell)) :
      (chooseTuple ell part slot : ℝ) ≤ exp (height / (100 * (depth ell : ℝ))) := by
    obtain ⟨isPrime, _, upper⟩ := eligible.primes _ (tuple_supply eligible large member slot)
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr isPrime.pos)).mp upper
  refine (prod_le_prod₀ (g := fun _ ↦ exp (height / (100 * (depth ell : ℝ))))
    (fun _ _ ↦ Nat.cast_nonneg _) (fun slot _ ↦ bound slot)).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
  have pos : 0 < (depth ell : ℝ) := Nat.cast_pos.mpr eligible.slots
  congr 1
  field_simp

theorem Successful.short {chosen : Finset ℕ} {ell : ℝ} {width start : ℕ} {table : ℕ → ℕ}
    {group : GroupKey (depth ell)} {draw : Lists.Draw (depth ell) (samples ell)}
    (success : Successful chosen ell width start table group draw)
    (eligible : Extension ell (log width) (log start) chosen) (ready : Ready ell)
    (positive : 0 < width) (startPos : 0 < start) (low : 0.36 * log width ≤ log start)
    (high : ell ^ 2 ≤ log start) (origin : ℕ) : lengthOf width origin group.1 ≤ start ^ 2 := by
  obtain ⟨part, member, rfl⟩ := mem_image.mp success.listed
  have widthReal : 0 < (width : ℝ) := Nat.cast_pos.mpr positive
  have startReal : 0 < (start : ℝ) := Nat.cast_pos.mpr startPos
  have corePos : 0 < ((key ell part).1 : ℝ) :=
    Nat.cast_pos.mpr (Square.modulus_pos (sdiff_subset.trans
      (Square.active_inside (mem_filter.mp member).1)))
  have above : exp (log width - log start - 100 * ell) < Square.size part :=
    (mem_filter.mp member).2.1
  rw [← original_size eligible ready.1 member] at above
  have estimate := above.trans_le (mul_le_mul_of_nonneg_left
    (tuple_product_bound eligible ready.1 member) corePos.le)
  have lower := log_lt_log (exp_pos _) estimate
  rw [log_exp, log_mul corePos.ne' (exp_pos _).ne', log_exp] at lower
  have room : 1000 * ell ≤ ell ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [ready.1]) (by linarith [ready.1])
  have short : (width : ℝ) / (key ell part).1 < (start : ℝ) ^ 2 := by
    rw [← log_lt_log_iff (div_pos widthReal corePos) (by positivity),
      log_div widthReal.ne' corePos.ne', log_pow, Nat.cast_ofNat]
    linarith only [low, high, room, lower, sq_nonneg ell]
  have rounded : (lengthOf width origin (key ell part).1 : ℝ) < (start : ℝ) ^ 2 + 1 := by
    linarith only [length_bound width origin (key ell part).1, short]
  exact Nat.le_of_lt_succ (by exact_mod_cast rounded)

end Jacobsthal.Cartesian
