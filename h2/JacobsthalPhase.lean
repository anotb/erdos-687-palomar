-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Edited for Lean 4.34.1. Narrowed Mathlib imports for the Windows build.
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.WeightedFareySieve

@[expose] public section

open AnalyticNumberTheory.SieveMethods Finset

namespace Jacobsthal.Spectrum

theorem e_orthogonal {prime : ℕ} (pos : 0 < prime) (left right : ℕ) :
    (∑ freq ∈ range prime, e ((freq : ℝ) / prime * left) *
      star (e ((freq : ℝ) / prime * right))) =
      if left % prime = right % prime then (prime : ℂ) else 0 := by
  let _ : NeZero prime := ⟨pos.ne'⟩
  calc
    _ = ∑ freq : ZMod prime, ZMod.stdAddChar (freq * ((left : ZMod prime) - (right : ZMod prime))) := by
      refine sum_bij' (fun freq _ ↦ (freq : ZMod prime)) (fun freq _ ↦ freq.val)
        (fun _ _ ↦ mem_univ _) (fun freq _ ↦ mem_range.mpr freq.val_lt)
        (fun _ member ↦ ZMod.val_natCast_of_lt (mem_range.mp member))
        (fun freq _ ↦ ZMod.natCast_zmod_val freq) ?_
      intro freq _
      have integer : (freq : ZMod prime) * ((left : ZMod prime) - (right : ZMod prime)) =
          (((freq : ℤ) * ((left : ℤ) - right) : ℤ) : ZMod prime) := by
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      rw [← e_neg, ← e_add, integer, ZMod.stdAddChar_coe, e]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar prime)]
      simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff', ZMod.card, apply_ite, Nat.cast_zero]
      split <;> simp_all

end Jacobsthal.Spectrum
