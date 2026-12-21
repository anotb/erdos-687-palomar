-- Ported to the Lean 4.35.0-rc2 module system and Mathlib 0653561.
module

public import JacobsthalPsiAP
public import JacobsthalSlope
public import JacobsthalSpan

@[expose] public section

open Real Finset
open scoped Classical

noncomputable section

namespace Jacobsthal.Page

variable (family : Family) {data : EndData} {width value : ℕ} {residue : ℕ → ℕ}
    {side : Bool} {part : Finset ℕ}

def Family.jump (data : EndData) (width : ℕ) (side : Bool) (value : ℕ) :=
  exceptionalTerm (family.beta width) (upperEdge data width side value) -
    exceptionalTerm (family.beta width) (lowerEdge data width side value)

def Family.piece (data : EndData) (width : ℕ) (residue : ℕ → ℕ)
    (side : Bool) (value : ℕ) (part : Finset ℕ) :=
  localWeight data part *
    (span data width side value -
      family.symbol width (intersectionMod data part) (representative data residue side value part) *
        family.jump data width side value) / data.denominator.totient

def Family.full (data : EndData) (width : ℕ) (residue : ℕ → ℕ) (side : Bool) (value : ℕ) :=
  (law data width residue).mass value * value / data.denominator *
    (span data width side value -
      (family.profile data width residue).coefficient side value * family.jump data width side value)

theorem Family.beta_nonneg (width : ℕ) : 0 ≤ family.beta width := by
  rcases (family.picked width).choice with absent | marked
  · exact absent.2.ge
  obtain ⟨_, _, _, _, _, _, half, _⟩ := marked
  linarith only [half]

theorem Family.jump_bounds (left : 1 ≤ lowerEdge data width side value) :
    0 ≤ family.jump data width side value ∧
      family.jump data width side value ≤ span data width side value := by
  obtain ⟨ratio, bounds, equality⟩ := exceptional_ratio (family.beta_nonneg width)
    (family.beta_lt width).le left (edge_order ..)
  rw [jump, equality]
  exact ⟨mul_nonneg (span_nonneg ..) bounds.1, mul_le_of_le_one_right (span_nonneg ..) bounds.2⟩

theorem Family.piece_eq (positive : 0 < data.denominator) (width : ℕ) (residue : ℕ → ℕ)
    (side : Bool) (value : ℕ) (part : Finset ℕ) :
    family.piece data width residue side value part =
      family.mainTerm width (intersectionMod data part) (representative data residue side value part)
        (upperEdge data width side value) -
      family.mainTerm width (intersectionMod data part) (representative data residue side value part)
        (lowerEdge data width side value) := by
  have pos : (data.denominator.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr positive).ne'
  unfold piece localWeight mainTerm span jump
  rw [div_mul_eq_mul_div, ← sub_div, div_right_comm, mul_div_cancel_left₀ _ pos]
  ring

theorem Family.piece_bound (positive : 0 < data.denominator)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (member : value ∈ (law data width residue).samples)
    (inside : part ⊆ active data width residue value)
    (left : 1 ≤ lowerEdge data width side value) :
    |family.piece data width residue side value part| ≤
      2 * span data width side value * localWeight data part := by
  have first := span_nonneg data width side value
  obtain ⟨second, small⟩ := family.jump_bounds left
  have scalar : 0 ≤ localWeight data part := by unfold localWeight; positivity
  have totient : (1 : ℝ) ≤ data.denominator.totient := by
    exact_mod_cast (Nat.totient_pos.mpr positive)
  unfold piece
  rw [abs_div, abs_mul, abs_of_nonneg scalar,
    abs_of_nonneg (Nat.cast_nonneg data.denominator.totient : (0 : ℝ) ≤ _)]
  refine (div_le_self (mul_nonneg scalar (abs_nonneg _)) totient).trans ?_
  rw [mul_comm (2 * _)]
  apply mul_le_mul_of_nonneg_left _ scalar
  rw [family.symbol_eq side positive reduced member inside, abs_le]
  split
  · split <;> constructor <;> linarith only [first, second, small]
  · constructor <;> linarith only [first]

theorem Family.full_sum (side : Bool) (positive : 0 < data.denominator)
    (reduced : Nat.Coprime data.denominator data.numerator.natAbs)
    (member : value ∈ (law data width residue).samples)
    (nonzero : (law data width residue).mass value ≠ 0) :
    (∑ part ∈ (active data width residue value).powerset,
      (-1 : ℝ) ^ part.card * family.piece data width residue side value part) =
      family.full data width residue side value := by
  let result := span data width side value
  let extra := family.jump data width side value
  let sign (part : Finset ℕ) := family.symbol width (intersectionMod data part)
    (representative data residue side value part)
  have term (part : Finset ℕ) :
      (-1 : ℝ) ^ part.card * family.piece data width residue side value part =
        ((-1 : ℝ) ^ part.card * localWeight data part * result -
          (-1 : ℝ) ^ part.card * localWeight data part * sign part * extra) /
            data.denominator.totient := by
    unfold piece result sign extra
    ring
  simp_rw [term]
  rw [← sum_div, sum_sub_distrib, ← sum_mul, ← sum_mul, ordinary_sum family positive member]
  unfold sign
  rw [family.character_sum side positive reduced member nonzero]
  have pos : (data.denominator.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr positive).ne'
  unfold volume full result extra
  apply (div_eq_iff pos).mpr
  ring

end Jacobsthal.Page
