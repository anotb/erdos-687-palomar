-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import H2ANT.PrimeDistribution.PageRegion

@[expose] public section

open H2ANT.DirichletLFunctions
open Real

noncomputable section

namespace Jacobsthal.Page

abbrev Source := Σ modulus : ℕ, DirichletCharacter ℂ modulus

def source {modulus : ℕ} (chi : DirichletCharacter ℂ modulus) : Source :=
  ⟨chi.conductor, chi.primitiveCharacter⟩

def strip (limit radius : ℝ) (point : ℂ) : Prop :=
  1 - radius / log ((limit + 2) * (|point.im| + 2)) ≤ point.re

def Marked (limit radius : ℝ) (key : Source) (beta : ℝ) : Prop :=
  ∃ _ : NeZero key.1, 2 ≤ key.1 ∧ (key.1 : ℝ) ≤ limit ∧ key.2.IsPrimitive ∧
    IsReal key.2 ∧ key.2 ≠ 1 ∧ 1 / 2 ≤ beta ∧ beta < 1 ∧ strip limit radius beta ∧
    DirichletCharacter.LFunction key.2 (beta : ℂ) = 0

def ClassicalRegion (radius : ℝ) : Prop :=
  ∀ {modulus : ℕ} [NeZero modulus] (chi : DirichletCharacter ℂ modulus) (point : ℂ),
    (chi ≠ 1 ∨ point ≠ 1) →
    1 - radius / log ((modulus : ℝ) * (|point.im| + 2)) ≤ point.re →
    DirichletCharacter.LFunction chi point = 0 →
    IsReal chi ∧ chi ≠ 1 ∧ point.im = 0 ∧ point.re < 1 ∧
      analyticOrderNatAt (DirichletCharacter.LFunction chi) point = 1 ∧
      ∀ real : ℝ, 1 - radius / log (2 * (modulus : ℝ)) ≤ real →
        DirichletCharacter.LFunction chi (real : ℂ) = 0 → real = point.re

structure Selection (limit radius : ℝ) (key : Source) (beta : ℝ) : Prop where
  choice : (key.1 = 0 ∧ beta = 0) ∨ Marked limit radius key beta
  locate : ∀ {modulus : ℕ} [NeZero modulus], (modulus : ℝ) ≤ limit →
    ∀ {chi : DirichletCharacter ℂ modulus}, chi ≠ 1 → ∀ {point : ℂ}, strip limit radius point →
      DirichletCharacter.LFunction chi point = 0 →
      source chi = key ∧ point = (beta : ℂ) ∧
        analyticOrderNatAt (DirichletCharacter.LFunction chi) point = 1

variable {limit radius wide : ℝ} {key : Source} {beta : ℝ}

theorem strip.compare {modulus : ℕ} [NeZero modulus] {point : ℂ}
    (inside : strip limit radius point) (positive : 0 < radius)
    (smaller : radius ≤ wide) (small : (modulus : ℝ) ≤ limit) :
    1 - wide / log ((modulus : ℝ) * (|point.im| + 2)) ≤ point.re := by
  have one : 1 ≤ (modulus : ℝ) := by exact_mod_cast NeZero.pos modulus
  have high : 1 < (modulus : ℝ) * (|point.im| + 2) := by
    nlinarith only [one, abs_nonneg point.im]
  have order := log_le_log (zero_lt_one.trans high)
    (mul_le_mul_of_nonneg_right (show (modulus : ℝ) ≤ limit + 2 by linarith)
      (show 0 ≤ |point.im| + 2 by positivity))
  exact (sub_le_sub_left (div_le_div₀ (positive.trans_le smaller).le smaller
    (log_pos high) order) 1).trans inside

theorem strip.real_lower {point : ℂ} (inside : strip limit radius point)
    (large : 2 ≤ limit) (positive : 0 < radius) (small : radius ≤ 1 / 4) :
    1 / 2 ≤ point.re := by
  have big : 1 ≤ log ((limit + 2) * (|point.im| + 2)) := by
    rw [le_log_iff_exp_le (by positivity)]
    nlinarith only [exp_one_lt_d9, large, abs_nonneg point.im]
  exact le_trans (by linarith only [div_le_self positive.le big, small]) inside

theorem descend {modulus : ℕ} [NeZero modulus] (large : 2 ≤ limit)
    (positive : 0 < radius) (small : radius ≤ 1 / 4)
    (smaller : radius ≤ wide) (region : ClassicalRegion wide)
    (bounded : (modulus : ℝ) ≤ limit) {chi : DirichletCharacter ℂ modulus} (nonprincipal : chi ≠ 1)
    {point : ℂ} (inside : strip limit radius point) (zero : DirichletCharacter.LFunction chi point = 0) :
    Marked limit radius (source chi) point.re ∧ point = (point.re : ℂ) ∧
      analyticOrderNatAt (DirichletCharacter.LFunction chi) point = 1 := by
  have half := inside.real_lower large positive small
  have left : 0 < point.re := by linarith
  obtain ⟨_, _, real, right, simple, _⟩ := region chi point (.inl nonprincipal)
    (inside.compare positive smaller bounded) zero
  have eq : point = (point.re : ℂ) := Complex.ext rfl (by simpa using real)
  let : NeZero chi.conductor := ⟨chi.conductor_ne_zero⟩
  have conductor : (chi.conductor : ℝ) ≤ limit :=
    ((Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (NeZero.pos modulus) chi.conductor_dvd_level)).trans bounded
  have notOne : chi.primitiveCharacter ≠ 1 := by
    intro same
    have lifted := chi.changeLevel_primitiveCharacter
    rw [same, DirichletCharacter.changeLevel_one] at lifted
    exact nonprincipal lifted.symm
  have transfer := (LFunction_changeLevel_strip_zero_order chi.conductor_dvd_level
    chi.primitiveCharacter left right).1
  rw [chi.changeLevel_primitiveCharacter] at transfer
  have primitiveZero := transfer.mp zero
  have realSource := (region chi.primitiveCharacter point (.inl notOne)
    (inside.compare positive smaller conductor) primitiveZero).1
  refine ⟨?_, eq, simple⟩
  refine ⟨inferInstanceAs (NeZero chi.conductor), le_trans (by decide : 2 ≤ 3)
    (three_le_conductor_of_ne_one nonprincipal), conductor, chi.primitiveCharacter_isPrimitive,
    realSource, notOne, half, right, ?_, ?_⟩
  · exact eq ▸ inside
  · exact eq ▸ primitiveZero

theorem Marked.unique {other : ℝ} (chosen : Marked limit radius key beta)
    (second : Marked limit radius key other) (positive : 0 < radius)
    (smaller : radius ≤ wide) (region : ClassicalRegion wide) : other = beta := by
  obtain ⟨inst, _, bound, _, _, nonprincipal, _, _, inside, zero⟩ := chosen
  obtain ⟨_, _, _, _, _, _, _, _, otherInside, otherZero⟩ := second
  have unique := (region key.2 (beta : ℂ) (.inl nonprincipal)
    (inside.compare positive smaller bound) zero).2.2.2.2.2
  have lower := otherInside.compare positive smaller bound
  simp only [Complex.ofReal_im, abs_zero, zero_add, Complex.ofReal_re, mul_comm (key.1 : ℝ)] at lower
  exact unique other lower otherZero

theorem Marked.lift {modulus : ℕ} [NeZero modulus] {chi : DirichletCharacter ℂ modulus}
    (mark : Marked limit radius (source chi) beta) :
    DirichletCharacter.LFunction chi (beta : ℂ) = 0 := by
  obtain ⟨_, _, _, _, _, _, half, right, _, zero⟩ := mark
  let : NeZero chi.conductor := ⟨chi.conductor_ne_zero⟩
  have transfer := (LFunction_changeLevel_strip_zero_order chi.conductor_dvd_level
    chi.primitiveCharacter (s := (beta : ℂ)) (by simpa using
      (show (0 : ℝ) < beta by linarith)) right).1
  rw [chi.changeLevel_primitiveCharacter] at transfer
  exact transfer.mpr zero

end Jacobsthal.Page
