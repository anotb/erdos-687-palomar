-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalProgression

@[expose] public section

open Real Finset

namespace Jacobsthal.Cartesian

open Denominator

private theorem row_exponent {ell : ℝ} {draw : Lists.Draw (depth ell) (samples ell)}
    (large : 100 ≤ ell) (tall : ∀ slot, exp (4 * ell) ≤ draw.box slot) :
    (∑ slot, (samples ell : ℝ) / draw.box slot) ≤ 1 := by
  have picks : (samples ell : ℝ) ≤ exp (0.01 * ell) := Nat.floor_le (exp_pos _).le
  have slots : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by linarith)
  calc
    _ ≤ ∑ _slot : Fin (depth ell), exp (-ell) := by
      refine sum_le_sum fun slot _ => ?_
      refine (div_le_div₀ (exp_pos _).le picks (exp_pos _) (tall slot)).trans ?_
      rw [← exp_sub, exp_le_exp]
      linarith
    _ ≤ 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
      linarith only [slots, large, add_one_le_exp ell]

theorem Successful.weighted_length {chosen : Finset ℕ} {ell : ℝ} {width start : ℕ}
    {table : ℕ → ℕ} {group : GroupKey (depth ell)}
    {draw : Lists.Draw (depth ell) (samples ell)}
    (success : Successful chosen ell width start table group draw)
    (eligible : Extension ell (log width) (log start) chosen) (ready : Ready ell)
    (positive : 0 < width) (startPos : 0 < start) (origin : ℕ) :
    (lengthOf width origin group.1 : ℝ) * draw.rowCost ≤ exp ((200 + gap) * ell) * start := by
  obtain ⟨part, member, rfl⟩ := mem_image.mp success.listed
  change part ∈ Square.retained chosen ell (log width - log start) at member
  have large : 100 ≤ ell := by linarith only [ready.1]
  have gapPos : 0 ≤ gap := by linarith only [gap_large]
  have ellPos : 0 ≤ ell := by linarith
  have startReal : 0 < (start : ℝ) := Nat.cast_pos.mpr startPos
  have corePos : 0 < ((key ell part).1 : ℝ) := Nat.cast_pos.mpr
    (Square.modulus_pos (sdiff_subset.trans (Square.active_inside (mem_filter.mp member).1)))
  have slotBounds (slot : Fin (depth ell)) :
      exp (4 * ell) ≤ draw.box slot ∧ (chooseTuple ell part slot : ℝ) ≤ draw.box slot * exp gap := by
    obtain ⟨isPrime, above, _⟩ := supply_mem (tuple_supply eligible ready.1 member slot)
    have below := (mem_bin.mp (assigned isPrime)).2.2
    rw [success.scales]
    change exp (4 * ell) ≤ exp (base (index (chooseTuple ell part slot))) ∧
      (chooseTuple ell part slot : ℝ) ≤ exp (base (index (chooseTuple ell part slot))) * exp gap
    constructor
    · apply exp_le_exp.mpr
      nlinarith only [large, ready.2.1, above, below, mul_le_mul_of_nonneg_right large ellPos]
    · rw [← exp_add]
      exact (log_le_iff_le_exp (Nat.cast_pos.mpr isPrime.pos)).mp below
  let boxes := ∏ slot, draw.box slot
  have boxesLarge : 1 ≤ boxes := one_le_prod₀ fun slot _ =>
    (one_le_exp_iff.mpr (by positivity : 0 ≤ 4 * ell)).trans (slotBounds slot).1
  have boxesPos := zero_lt_one.trans_le boxesLarge
  have slots : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by positivity)
  have tupleSize : (∏ slot, (chooseTuple ell part slot : ℝ)) ≤ boxes * exp (ell * gap) := by
    refine (prod_le_prod₀ (fun slot _ => Nat.cast_nonneg (chooseTuple ell part slot))
      (fun slot _ => (slotBounds slot).2)).trans ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
    have short : (depth ell : ℝ) ≤ ell := by linarith only [slots, ellPos]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right short gapPos)) boxesPos.le
  have retained : exp (log width - log start - 100 * ell) ≤
      ((key ell part).1 : ℝ) * (boxes * exp (ell * gap)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tupleSize corePos.le)
    rw [original_size eligible ready.1 member]
    exact (mem_filter.mp member).2.1.le
  rw [exp_sub, exp_sub, exp_log (Nat.cast_pos.mpr positive), exp_log startReal,
    div_le_iff₀ (exp_pos _), div_le_iff₀ startReal] at retained
  let scale := exp (100 * ell + ell * gap) * start
  have main : (width : ℝ) / (key ell part).1 ≤ scale * boxes := by
    rw [div_le_iff₀ corePos]
    refine retained.trans_eq ?_
    unfold scale
    rw [exp_add]
    ring
  have reserve : 1 ≤ scale * boxes := by
    have high : 1 ≤ exp (100 * ell + ell * gap) := one_le_exp_iff.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le high (Nat.one_le_cast.mpr startPos)) boxesLarge
  have length : (lengthOf width origin (key ell part).1 : ℝ) ≤ 2 * (scale * boxes) :=
    (length_bound width origin (key ell part).1).trans (by linarith only [main, reserve])
  have overhead : 2 * exp 1 * exp (100 * ell + ell * gap) ≤ exp ((200 + gap) * ell) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos 1).le) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith only [large]
  have exponent := row_exponent (draw := draw) large (fun slot => (slotBounds slot).1)
  rw [Lists.Draw.rowCost, ← mul_div_assoc, div_le_iff₀ boxesPos]
  refine (mul_le_mul length (exp_le_exp.mpr exponent) (exp_pos _).le
    (by linarith only [reserve])).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right overhead startReal.le) boxesPos.le)
  unfold scale
  exact le_of_eq (by ring)

end Jacobsthal.Cartesian
