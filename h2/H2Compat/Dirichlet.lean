-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
-- Adapted for Lean 4.34.1 from Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
/-
Copyright (c) 2022 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
/-
Copyright (c) 2023 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, David Loeffler, Terence Tao
-/
/-
Copyright (c) 2023 Ashvni Narayanan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashvni Narayanan, Moritz Firsching, Michael Stoll
-/

module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.GaussSum

@[expose] public section

namespace H2Compat

open Complex DirichletCharacter

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem primitive_inv (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [isPrimitive_def, conductor_inv]
  exact hχ

lemma even_one : (1 : DirichletCharacter ℂ N).Even :=
  MulChar.one_apply isUnit_neg_one

lemma norm_neg_one (χ : DirichletCharacter ℂ N) : ‖χ (-1)‖ = 1 := by
  simpa using χ.unit_norm_eq_one (-1)

lemma gaussSum_inv_right (χ : DirichletCharacter ℂ N) (ψ : AddChar (ZMod N) ℂ) :
    gaussSum χ ψ⁻¹ = χ (-1) * gaussSum χ ψ := by
  rw [AddChar.inv_mulShift, show (-1 : ZMod N) = ((-1 : (ZMod N)ˣ) : ZMod N) by simp,
    gaussSum_mulShift_eq, MulChar.inv_apply, Ring.inverse_unit]
  simp

private lemma gaussSum_inv_eq_conj (χ : DirichletCharacter ℂ N) (ψ : AddChar (ZMod N) ℂ) :
    gaussSum χ⁻¹ ψ = χ (-1) * starRingEnd ℂ (gaussSum χ ψ) := by
  rw [starRingEnd_apply, star_gaussSum_eq, gaussSum_inv_right, ← mul_assoc,
    ← MulChar.mul_apply]
  simp [MulChar.one_apply isUnit_neg_one]

private lemma norm_gaussSum_inv (χ : DirichletCharacter ℂ N) (ψ : AddChar (ZMod N) ℂ) :
    ‖gaussSum χ⁻¹ ψ‖ = ‖gaussSum χ ψ‖ := by
  simp [gaussSum_inv_eq_conj, norm_neg_one]

private theorem rootNumber_mul_rootNumber_inv (hχ : χ.IsPrimitive) :
    rootNumber χ * rootNumber χ⁻¹ = 1 := by
  have hne : completedLFunction χ 2 ≠ 0 := by
    intro hz
    apply LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num : (2 : ℂ) ≠ 1)) (by norm_num)
    rw [LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl (by norm_num)), hz, zero_div]
  have h₂ : completedLFunction χ 2 =
      (N : ℂ) ^ (-(3 / 2 : ℂ)) * rootNumber χ * completedLFunction χ⁻¹ (-1) := by
    convert hχ.completedLFunction_one_sub (-1) <;> norm_num
  have hm : completedLFunction χ⁻¹ (-1) =
      (N : ℂ) ^ (3 / 2 : ℂ) * rootNumber χ⁻¹ * completedLFunction χ 2 := by
    convert (primitive_inv hχ).completedLFunction_one_sub 2 <;> norm_num
  rw [hm, cpow_neg] at h₂
  have hp : (N : ℂ) ^ (3 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne _)))
  apply mul_right_cancel₀ hne
  rw [one_mul]
  exact (show completedLFunction χ 2 =
      rootNumber χ * rootNumber χ⁻¹ * completedLFunction χ 2 from
    h₂.trans (by field_simp)).symm

theorem norm_rootNumber (hχ : χ.IsPrimitive) : ‖rootNumber χ‖ = 1 := by
  have heq : ‖rootNumber χ‖ = ‖rootNumber χ⁻¹‖ := by
    simp only [rootNumber, norm_div, norm_pow, norm_I, one_pow, norm_gaussSum_inv]
  have hp : ‖rootNumber χ‖ * ‖rootNumber χ⁻¹‖ = 1 := by
    rw [← norm_mul, rootNumber_mul_rootNumber_inv hχ, norm_one]
  nlinarith [norm_nonneg (rootNumber χ)]

theorem norm_gaussSum_stdAddChar (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N := by
  have heq : ‖gaussSum χ ZMod.stdAddChar‖ / Real.sqrt N = ‖rootNumber χ‖ := by
    simp [rootNumber, -pow_ite, norm_natCast_cpow_of_pos, NeZero.pos, Real.sqrt_eq_rpow]
  rw [norm_rootNumber hχ] at heq
  have hpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  exact (div_eq_one_iff_eq hpos.ne').mp heq

end H2Compat
